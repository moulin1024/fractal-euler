import FractalPaper.TransferEuler
import FractalPaper.TransferLaunch

/-! The physical transfer window. The residual of the peak trajectory
is paid for by the Euler estimate, leaving just the mother quantities
and the inverse stretch to estimate on the physical slab. -/

open Set TorusEuler

namespace FractalPaper.Handover
noncomputable section

def ell (M b : ℝ) := Real.sqrt (M / (2*b))
def transferSpeed (M b : ℝ) := 2*b*ell M b

variable {s T s₀ D κ b M ε : ℝ} {A E Y : ℝ → Op} {a k : ℝ → Vec3}

theorem ell_pos (hM : 0 < M) (hb : 0 < b) : 0 < ell M b := by
  unfold ell
  positivity

theorem transferSpeed_pos (hM : 0 < M) (hb : 0 < b) : 0 < transferSpeed M b :=
  mul_pos (by positivity) (ell_pos hM hb)

theorem transferSpeed_mass (hM : 0 < M) (hb : 0 < b) :
    transferSpeed M b * ell M b = M := by
  rw [transferSpeed,mul_assoc,← sq,ell,Real.sq_sqrt (by positivity)]
  field_simp

theorem transferSpeed_eq (hM : 0 < M) (hb : 0 < b) :
    transferSpeed M b = Real.sqrt (2*b*M) := by
  refine (sq_eq_sq₀ (transferSpeed_pos hM hb).le (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ = 2*b*(transferSpeed M b * ell M b) := by unfold transferSpeed; ring
    _ = _ := by rw [transferSpeed_mass hM hb]

theorem Pair.mono {I I' : Set ℝ} (h : Pair I A a k) (sub : I' ⊆ I) : Pair I' A a k :=
  ⟨fun t ht => (h.covector t (sub ht)).mono sub,
    fun t ht => (h.wave t (sub ht)).mono sub,
    fun t ht => h.ortho t (sub ht),fun t ht => h.apos t (sub ht),fun t ht => h.kpos t (sub ht)⟩

theorem window_of_data (hd : 1 ≤ D) (hκ : 0 < κ) (hk : κ ≤ 1/100000000)
    (hb : 1/2 ≤ b) (hM : 0 < M)
    (small : ε*(2+D/κ)^20 ≤ 1/10000000000000000)
    (h : Pair (slab s (transferSpeed M b) (D/κ+1)) A a k)
    (hc : ContinuousOn A (slab s (transferSpeed M b) (D/κ+1)))
    (he : ContinuousOn E (slab s (transferSpeed M b) (D/κ+1)))
    (hs : ∀ t ∈ slab s (transferSpeed M b) (D/κ+1),
      errSize (ell M b) M b κ (A t) (a t) (k t) (E t) ≤ ε) :
    Window s (D/κ+1) (ell M b) M (transferSpeed M b) κ b (2+D/κ) ε A E a k := by
  have hb₀ : 0 < b := by linarith only [hb]
  have hD := zero_lt_one.trans_le hd
  exact ⟨by positivity,hb₀,ell_pos hM hb₀,rfl,(transferSpeed_mass hM hb₀).symm,hκ,
    hk.trans (by norm_num),by linarith only,small.trans (by norm_num),h,hc,he,hs⟩

theorem drive_eulerError (A Y : ℝ → Op) (a k : ℝ → Vec3) :
    drive A a k (eulerError A Y a k) = Y :=
  funext (driver_eulerError A Y a k)

theorem EulerTransfer.window (e : EulerTransfer s₀ T M A Y a k)
    (hd : 1 ≤ D) (hκ : 0 < κ) (hk : κ ≤ 1/100000000) (hb : 1/2 ≤ b) (hM : 0 < M)
    (small : ε*(2+D/κ)^20 ≤ 1/10000000000000000)
    (sub : slab s (transferSpeed M b) (D/κ+1) ⊆ Icc s₀ T)
    (hs : ∀ t ∈ slab s (transferSpeed M b) (D/κ+1),
      errSize (ell M b) M b κ (A t) (a t) (k t) 0 + M^(-100:ℝ)/b ≤ ε) :
    Window s (D/κ+1) (ell M b) M (transferSpeed M b) κ b (2+D/κ) ε A
      (eulerError A Y a k) a k := by
  refine window_of_data hd hκ hk hb hM small (e.pair.mono sub)
    (e.continuousA.mono sub) (e.continuousE.mono sub) ?_
  intro t ht
  have budget := hs t ht
  have bound := div_le_div_of_nonneg_right (e.bound t (sub ht)) (by linarith only [hb] : 0 ≤ b)
  dsimp only [errSize] at budget ⊢
  rw [norm_zero,zero_div,add_zero] at budget
  linarith only [budget,bound]

end
end FractalPaper.Handover
