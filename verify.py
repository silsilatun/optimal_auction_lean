"""Rebuild the theorem from source, one Lean process at a time."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:public +)?import +(?:all +)?([\w.]+)\s*$", re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true",
                        help="Fetch the pinned packages and only the required mathlib cache, then exit.")
    args = parser.parse_args()
    lean = shutil.which("lean")
    if lean is None:
        raise RuntimeError("Install Lean with Elan and make lean available on PATH.")
    tag = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if f"version {tag}," not in version:
        raise RuntimeError(f"Lean {tag} is required. Found {version}")
    if args.prepare:
        # Lake materializes the commits from lake-manifest.json on first use.
        subprocess.run(["lake", "env", "lean", "--version"], cwd=ROOT, check=True)

    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = ROOT / manifest["packagesDir"]
    libraries = []
    for package in manifest["packages"]:
        checkout = packages / package["name"]
        if not checkout.is_dir():
            raise RuntimeError("Fetch the fixed dependencies first: python verify.py --prepare")
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
        if rev != package["rev"]:
            raise RuntimeError(f"Wrong revision for {package['name']}: {rev}")
        # Rebuild the economic envelope theorem from the pinned sources as well.
        if package["name"] != "matheconlib":
            libraries.append(checkout / ".lake/build/lib/lean")

    bases = {"ShiftedAuction": ROOT, "MathEconLib": packages / "matheconlib"}
    sources = {}
    mathlib_imports = set()

    def visit(name):
        if name in sources:
            return
        base = bases[name.split(".")[0]]
        source = base / (name.replace(".", "/") + ".lean")
        for dep in IMPORT.findall(source.read_text(encoding="utf-8-sig")):
            if dep.split(".")[0] in bases:
                visit(dep)
            elif dep.startswith("Mathlib."):
                mathlib_imports.add(dep)
        sources[name] = (base, source)

    visit("ShiftedAuction")
    if args.prepare:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(mathlib_imports)],
                       cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True)
        return
    with tempfile.TemporaryDirectory(prefix="mstar-proof-") as tmp:
        output = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *libraries])),
                   LEAN_NUM_THREADS="1")
        print(version, flush=True)
        for index, (name, (base, source)) in enumerate(sources.items(), 1):
            print(f"[{index}/{len(sources)}] {name}", flush=True)
            target = output / (name.replace(".", "/") + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([lean, "-j1", "-o", target, source], cwd=base, env=env, check=True)
    print("Verified ShiftedAuction.mstar_optimality and its allowed axioms.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
