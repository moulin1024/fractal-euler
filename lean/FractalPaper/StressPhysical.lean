import FractalPaper.StressLabel
import TorusEuler.HierarchySourceBounds
import TorusEuler.ParentResidualEstimates
import TorusEuler.Paper.Proofs.S5b.Library.Fields

/-!
# Recover physical estimates from ABC's mixed label seminorm

At fixed angle a spatial word is a mixed word with no fast letters.
The directional derivatives commute, so sorting gives a term already
controlled by ABC's finite seminorm. The inverse flow then restores the
Eulerian spatial variables.
-/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff

namespace FractalPaper.Branch
noncomputable section

open Endpoint

set_option maxHeartbeats 600000

variable {T L K H B t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slow_word_slice (ℓ δ : ℝ) {f : Vec3 × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (θ : ℝ) (α : Word) (x : Vec3) :
    phaseOperatorWord (hierarchyMixedDirection ℓ δ) (α.map Fin.castSucc) f (x,θ) =
      phaseOperatorWord (hierarchyLabelDirection ℓ) α (fun y => f (y,θ)) x := by
  induction α generalizing x with
  | nil => rfl
  | cons i α ih =>
    let g := phaseOperatorWord (hierarchyMixedDirection ℓ δ) (α.map Fin.castSucc) f
    have hg : ContDiff ℝ ∞ g :=
      contDiff_phaseOperatorWord (fun _ => contDiff_const) hf _
    have he : phaseOperatorWord (hierarchyLabelDirection ℓ) α (fun y => f (y,θ)) =
        fun y => g (y,θ) := funext fun y => (ih y).symm
    have hd : fderiv ℝ (fun y => g (y,θ)) x =
        (fderiv ℝ g (x,θ)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ) :=
      ((hg.differentiable (by simp) (x,θ)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ)).fderiv
    change fderiv ℝ g (x,θ) (hierarchyMixedDirection ℓ δ i.castSucc (x,θ)) =
      fderiv ℝ (phaseOperatorWord (hierarchyLabelDirection ℓ) α (fun y => f (y,θ))) x
        (hierarchyLabelDirection ℓ i x)
    rw [he, hd]
    simp [hierarchyMixedDirection, hierarchyLabelDirection, phaseCoordinateDirection]
    rw [← map_smul]
    simp only [Prod.smul_mk, smul_zero]

theorem mixed_of_admissible (ℓ δ : ℝ) {m : ℕ}
    (f : HierarchyTwistedProfile T k E) (ht : t ∈ Icc 0 T)
    (w : List (Fin 4)) (hw : w.length ≤ m) (x : Vec3 × ℝ)
    (h : ∀ v ∈ hierarchyAdmissibleWords (Fin 4) m,
      ‖phaseOperatorWord (hierarchyMixedDirection ℓ δ) v (fun z => f.val.val.val (t,z)) x‖ ≤ B) :
    ‖phaseOperatorWord (hierarchyMixedDirection ℓ δ) w (fun z => f.val.val.val (t,z)) x‖ ≤ B := by
  let v := w.mergeSort (fun a b => decide (a ≤ b))
  have hp : v.Perm w := List.mergeSort_perm _ _
  have hv : v ∈ hierarchyAdmissibleWords (Fin 4) m :=
    mem_hierarchyAdmissibleWords.mpr ⟨hp.length_eq.trans_le hw, List.pairwise_mergeSort' _ _⟩
  have he : phaseOperatorWord (hierarchyMixedDirection ℓ δ) w (fun z => f.val.val.val (t,z)) =
      phaseOperatorWord (hierarchyMixedDirection ℓ δ) v (fun z => f.val.val.val (t,z)) :=
    phaseOperatorWord_constantDirections_perm (fun i => hierarchyMixedDirection ℓ δ i 0)
      (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht) hp.symm
  rw [he]
  exact h v hv

theorem mixed_word_bound (hT : 0 < T) (ℓ δ : ℝ) {m : ℕ}
    (f : HierarchyTwistedProfile T k E) (ht : t ∈ Icc 0 T)
    (w : List (Fin 4)) (hw : w.length ≤ m) (x : Vec3 × ℝ) :
    ‖phaseOperatorWord (hierarchyMixedDirection ℓ δ) w (fun z => f.val.val.val (t,z)) x‖ ≤
      unweightedSeminorm False ℓ δ m hT f := by
  refine mixed_of_admissible ℓ δ f ht w hw x ?_
  intro v hv
  have h := norm_word_le_hierarchyFiniteWordNorm False
    (fun p _ => hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ δ False p f
      Subset.rfl (fun _ => 1) (B := 1) (by simp)) hv (⟨t,ht⟩ : Icc (0:ℝ) T) x
  change _ ≤ hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ δ) m
    (fun r : Icc (0:ℝ) T => fun y => (1:ℝ) • f.val.val.val (r,y))
  simpa only [one_smul] using h

theorem label_of_mixed_bound (hL : 0 < L) (δ : ℝ) (m : ℕ)
    (f : HierarchyTwistedProfile T k E) (ht : t ∈ Icc 0 T) (θ : ℝ)
    (hB : 0 ≤ B)
    (hmix : ∀ w : List (Fin 4), w.length ≤ m → ∀ x,
      ‖phaseOperatorWord (hierarchyMixedDirection L⁻¹ δ) w
        (fun z => f.val.val.val (t,z)) x‖ ≤ B) :
    Weighted m L (3^m * B) (fun a => f.val.val.val (t,a,θ)) := by
  let g (a : Vec3) := f.val.val.val (t,a,θ)
  have hc : ContDiff ℝ ∞ g := (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht).comp
    (contDiff_id.prodMk contDiff_const)
  have hw (d : ℕ) (hd : d ≤ m) (a : Vec3) (p : Fin d → Fin 3) :
      ‖spatialDerivativeWord (List.ofFn p) g a‖ ≤ B * L^d := by
    have h := (hmix ((List.ofFn p).map Fin.castSucc)
      (by simpa using hd : ((List.ofFn p).map Fin.castSucc).length ≤ m) (a,θ))
    rw [slow_word_slice L⁻¹ δ (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht),
      phaseOperatorWord_hierarchyLabelDirection_eq_smul _ hc, norm_smul, List.length_ofFn,
      Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity),
      mul_comm] at h
    exact h
  intro d hd a
  refine (TorusEuler.Paper.S5b.norm_iteratedFDeriv_le_sum_words hc d a).trans ?_
  calc
    _ ≤ ∑ _ : Fin d → Fin 3, B * L^d := Finset.sum_le_sum fun p _ => hw d hd a p
    _ = 3^d * B * L^d := by simp [mul_assoc]
    _ ≤ _ := by gcongr; norm_num

theorem label_weighted (hT : 0 < T) (hL : 0 < L) (δ : ℝ) (m : ℕ)
    (f : HierarchyTwistedProfile T k E)
    (hf : unweightedSeminorm False L⁻¹ δ m hT f ≤ B) (ht : t ∈ Icc 0 T) (θ : ℝ) :
    Weighted m L (3^m * B) (fun a => f.val.val.val (t,a,θ)) := by
  exact label_of_mixed_bound hL δ m f ht θ
    ((apply_nonneg (unweightedSeminorm False L⁻¹ δ m hT) f).trans hf)
    (fun w hw x => (mixed_word_bound hT L⁻¹ δ f ht w hw x).trans hf)

theorem physical_of_label (bg : Background T L K H U X) (m : ℕ) (f : VP T k)
    (ht : t ∈ Icc 0 T) (θ : ℝ) (hf : Weighted m L B (fun a => f.val.val.val (t,a,θ))) :
    Weighted m L (changeCost m K * B) (fun y => Stress.phys X f t y θ) := by
  have hc : ContDiff ℝ ∞ (fun a => f.val.val.val (t,a,θ)) :=
    (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht).comp
      (contDiff_id.prodMk contDiff_const)
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr bg.pos.le
  exact hf.coord_comp
    (zero_le_one.trans bg.freq) (flowCost_one m bg.size) hc (Stress.inverse_smooth bg ht)
    (fun j hj hjm => bg.transition m ht h₀ j hj (by omega))

theorem physical_weighted (bg : Background T L K H U X) (δ : ℝ) (m : ℕ) (f : VP T k)
    (hf : unweightedSeminorm False L⁻¹ δ m bg.pos f ≤ B) (ht : t ∈ Icc 0 T) (θ : ℝ) :
    Weighted m L (changeCost m K * (3^m * B)) (fun y => Stress.phys X f t y θ) := by
  exact physical_of_label bg m f ht θ
    (label_weighted bg.pos (one_pos.trans_le bg.freq) δ m f hf ht θ)

end
end FractalPaper.Branch
