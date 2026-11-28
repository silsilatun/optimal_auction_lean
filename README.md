# Revenue-optimal auctions for two additive bidders and two uniformly valued items

This standalone Lean 4 project accompanies *Revenue-optimal auctions for two additive bidders with two uniformly valued items*. Its main theorem, `ShiftedAuction.mstar_optimality`, proves that a specified auction with a bundle reserve maximizes expected revenue for sufficiently large shifts of the uniform distribution. Competing mechanisms may withhold either item, randomize, and treat the bidders asymmetrically. [Theorem statement](ShiftedAuction/Main.lean) · [Proof](ShiftedAuction/Optimality.lean)

## Reproduce the verification

Download or clone this repository. Open a terminal in the directory containing this README. You will need Git, curl, Python 3.8 or later, and Elan, the Lean toolchain manager. From this directory, `lean --version` should report Lean 4.35.0 and `lake --version` should report the same Lean version. Elan downloads the pinned toolchain on first use. [Lean installation instructions](https://lean-lang.org/install/) · [Pinned toolchain](lean-toolchain)

Run the following commands from the repository root. If your Python 3 executable is named `python`, use that name in both commands.

```sh
python3 verify.py --prepare
python3 verify.py
```

The first command requires internet access on a fresh checkout. It uses Lake to fetch the packages pinned in the manifest, identifies the mathlib modules imported by the proof, and downloads their compiled cache and its dependencies. The second command checks the Lean version and the Git commit of each package. It rebuilds the 184 project source files and three MathEconLib modules (`SingleParameter.Basic`, `IC`, and `EnvelopeIC` in the same namespace) in dependency order in a fresh temporary directory. To repeat the verification in a prepared checkout, run the second command again. [Dependency manifest](lake-manifest.json) · [Verification script](verify.py)

Check that the second command exits successfully. Its final output should include these lines.

```text
'ShiftedAuction.mstar_optimality' depends on axioms: [propext, Classical.choice, Quot.sound]
Verified ShiftedAuction.mstar_optimality and its allowed axioms.
```

The first line comes from Lean. The entry point applies the named theorem to an explicit admissibility claim, revenue inequality, and revenue formula. It also collects the theorem's transitive axiom dependencies and fails if any fall outside the three listed above. This check would detect a proof placeholder (`sorry`) or a custom axiom on the dependency path to the theorem. [Verification entry point](ShiftedAuction.lean)

The verifier runs the proof modules sequentially with a single Lean worker.

For a standard Lake build, run `lake build +ShiftedAuction:olean` after the preparation command. This target includes the same theorem and axiom check. The Python verifier additionally rebuilds the proof modules in a fresh temporary directory. [Lake configuration](lakefile.toml)

## The theorem

Each of two bidders has additive values for two items. The four item values are independent and uniform on $[c,c+1]$. An admissible direct mechanism has Borel-measurable allocations and payments, integrable payments, and nonnegative allocation probabilities that sum to at most one per item at each report profile. Each bidder must weakly prefer reporting both values truthfully against every report by the other bidder (dominant-strategy incentive compatibility). Truthful utility must be nonnegative at every type profile (ex-post individual rationality). For randomized mechanisms these utilities use allocations and payments averaged over the mechanism's internal randomness, conditional on reports. [Model and admissibility](ShiftedAuction/Model.lean)

The candidate $`M_{\star}(c)`$ compares five outcomes. Either bidder can receive both items, each of the two splits gives one item to each bidder, and the seller can keep both items. Scores equal reported welfare plus an outcome-specific adjustment. The adjustment is zero for either bundle allocation, $-1/3$ for either split, and $2c+\varepsilon$ for no sale. Here $\varepsilon=(\sqrt{4c^2+6}-2c)/3$ is the positive root of $3\varepsilon^2+4c\varepsilon=2$. The mechanism specifies a common tie-breaking rule and a payment for each bidder. [Allocation and payments](ShiftedAuction/Mechanism.lean) · [Reserve](ShiftedAuction/Threshold.lean)

The sufficient threshold $`c_{\ast}`$ is given by

```math
u=\sqrt{(80/11)^2+26\log(800/543)},\qquad
H=u+\frac{3}{2u},\qquad
c_{\ast}=H-\frac{3}{H+\sqrt{H^2-9/2}}\simeq 7.93635342.
```

For every $`c\ge c_{\ast}`$, the candidate is admissible and every admissible mechanism $M$ satisfies

```math
\mathrm{Rev}(M)\le\mathrm{Rev}(M_{\star}(c))
=2c+\frac{637}{810}+\frac{\varepsilon^3}{12}+\frac{3\varepsilon^5}{40}.
```

The Lean definition of $`c_{\ast}`$ uses the exact expression. The theorem includes the endpoint $`c=c_{\ast}`$. [Threshold definitions](ShiftedAuction/Threshold.lean) · [Formal statement](ShiftedAuction/Main.lean)

## Guide to the proof

1. The revenue identity expresses each bidder’s expected payment through truthful utility. A certificate then gives a revenue upper bound for any admissible mechanism and conditions under which the candidate attains it. [Revenue identity](ShiftedAuction/SquareRevenue.lean) · [Revenue comparison](ShiftedAuction/Certificate.lean)
2. Fix the opponent’s type and partition the bidder’s type square into allocation regions. Integration by parts on these regions gives boundary contributions that cancel on shared edges. A separate construction treats the corner near the reserve. [Integration over the square](ShiftedAuction/SquareGluing.lean) · [Corner construction](ShiftedAuction/CornerSmallOpponent.lean)
3. Where the candidate awards both items to one bidder, each component of the field is at least $-c$. This bound allows the revenue comparison to cover mechanisms that withhold items. The final proof combines the bound, integrability, the slice certificates, and the candidate’s revenue. [Component bound](ShiftedAuction/ReserveFloor.lean) · [Integrability](ShiftedAuction/PhysicalIntegrability.lean) · [Final proof](ShiftedAuction/Optimality.lean)

The revenue calculation starts with $2c+637/810$ for the candidate without a reserve and adds the exact gain from introducing the reserve. The paper's separate Proposition 1.1 asserts that the no-reserve candidate is optimal among mechanisms that always sell both items, for every $c\ge 0$. The code proves the revenue of that candidate. Proposition 1.1's upper bound over all such mechanisms and the paper's further relaxation to gradient constraints lie outside the scope of the public theorem above. [No-reserve revenue](ShiftedAuction/SumDistribution.lean) · [Reserve increment](ShiftedAuction/ReserveRevenue.lean)
