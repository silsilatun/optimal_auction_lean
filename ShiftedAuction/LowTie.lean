module

public import ShiftedAuction.LowPureCertificate
public import ShiftedAuction.LowRadialCertificate

namespace ShiftedAuction

@[expose] public section
noncomputable section

theorem interface_tieSlack_nonneg {s p q : ℝ} (hz : interfaceLevel ≤ s) (hhi : s ≤ 11/80)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    0 ≤ mixingSlack s p q (interfaceWeight s) (deriv interfaceWeight s) := by
  have hlo := interfaceLevel_bounds.1.le.trans hz
  have hs : 0 < s := by linarith
  have hrad := interfaceRadialSlack_nonneg hlo hhi hp hp' hq hq'
  have hpure := pureStripSlack_nonneg hs (by linarith) hp hp' hq hq'
  have hw := interfaceWeight_nonneg hz
  have hw' : 0 ≤ 1-interfaceWeight s := by
    unfold interfaceWeight
    linarith [Real.exp_pos ((1/s^2-interfaceInv^2)/26)]
  rw [(hasDerivAt_interfaceWeight hs.ne').deriv]
  unfold mixingSlack
  convert add_nonneg (mul_nonneg hw' hrad) (mul_nonneg hw hpure) using 1
  ring

end

end

end ShiftedAuction
