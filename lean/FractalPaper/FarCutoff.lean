import FractalPaper.Definitions
import TorusEuler.OffOriginPressureAssembly

/-! A periodic near/far cutoff for an arbitrary compact singular set.
The kernel still has its singularities at the lattice, irrespective of
the singular set of the velocity. -/

open Set Metric TorusEuler
open scoped ContDiff

namespace FractalPaper.Bands

variable {K Y U : Set Vec3} {χ : Vec3 → ℝ}

private theorem translated_one_excludes_far (hp : SpatiallyPeriodic χ)
    (ho : IsOpen U) (hu : EqOn χ (fun _ => 1) U) {y : Vec3} (n : Fin 3 → ℤ)
    (hy : y + latticeVector n ∈ U) :
    y ∉ tsupport (fun z => 1 - χ z) := by
  let V := (fun z : Vec3 => z + latticeVector n) ⁻¹' U
  have hV : IsOpen V := ho.preimage (continuous_id.add continuous_const)
  have he : tsupport (fun z => 1 - χ z) ⊆ Vᶜ := by
    refine closure_minimal (fun z hz hv => hz ?_) hV.isClosed_compl
    change 1 - χ z = 0
    rw [← hp n z, hu (show z + latticeVector n ∈ U from hv), sub_self]
  exact fun h => he h hy

/-- Same output as the one-point cutoff in the pressure assembly, with
the exceptional lattice replaced by the periodization of any compact set. -/
theorem exists_periodic_far_cutoff (hK : IsCompact K) (hY : IsCompact Y)
    (hd : Disjoint K (periodize Y)) :
    ∃ (χ : Vec3 → ℝ) (U V : Set Vec3),
      ContDiff ℝ ∞ χ ∧ SpatiallyPeriodic χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      IsOpen U ∧ K ⊆ U ∧ EqOn χ (fun _ => 1) U ∧
      IsOpen V ∧ periodize Y ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      tsupport χ ⊆ (periodize Y)ᶜ ∧
      ∀ x ∈ K, ∀ y ∈ tsupport (fun z => 1 - χ z), x - y ∈ offOrigin := by
  classical
  let D := (fun p : Vec3 × Vec3 => p.1 - p.2) '' (K ×ˢ Y)
  have hc : IsCompact D := (hK.prod hY).image (continuous_fst.sub continuous_snd)
  have he : D ⊆ offOrigin := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ ⟨n,hn⟩
    change latticeVector n = x - y at hn
    exact disjoint_left.mp hd hx (mem_iUnion.mpr ⟨n,y,hy,by simp only [hn,add_sub_cancel]⟩)
  obtain ⟨g,A,B,hg,hp,hb,hA,hDA,h1,hB,hB0,h0,_,_⟩ :=
    exists_periodic_offOrigin_cutoff hc he
  let near (y : Y) := (fun z : Vec3 => z - y.val) ⁻¹' B
  have cover : Y ⊆ ⋃ y : Y, near y := by
    intro z hz
    refine mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    change z - z ∈ B
    rw [sub_self]
    exact hB0 ⟨0,by ext i; simp [latticeVector]⟩
  obtain ⟨F,hF⟩ := hY.elim_finite_subcover near
    (fun _ => hB.preimage (continuous_id.sub continuous_const)) cover
  let χ (x : Vec3) := ∏ y ∈ F, g (x - y.val)
  have smooth : ContDiff ℝ ∞ χ :=
    contDiff_prod (f := fun y : Y => fun x : Vec3 => g (x - y.val))
      (fun _ _ => hg.comp (contDiff_id.sub contDiff_const))
  have per : SpatiallyPeriodic χ := by
    intro n x
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [add_sub_right_comm,hp]
  have bounds (x : Vec3) : χ x ∈ Icc 0 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => (hb _).1),
      Finset.prod_le_one (fun _ _ => (hb _).1) (fun _ _ => (hb _).2)⟩
  let U := ⋂ y ∈ F, (fun z : Vec3 => z - y.val) ⁻¹' A
  have hU : IsOpen U :=
    isOpen_biInter_finset fun _ _ => hA.preimage (continuous_id.sub continuous_const)
  have hKU : K ⊆ U := by
    intro x hx
    exact mem_iInter₂.mpr fun y _ => hDA ⟨(x,y.val),⟨hx,y.property⟩,rfl⟩
  have unit : EqOn χ (fun _ => 1) U := by
    intro x hx
    exact Finset.prod_eq_one (fun y hy => h1 (mem_iInter₂.mp hx y hy))
  let V := ⋃ n : Fin 3 → ℤ, (fun z : Vec3 => z - latticeVector n) ⁻¹' (⋃ y ∈ F, near y)
  have hV : IsOpen V := isOpen_iUnion fun _ =>
    (isOpen_biUnion (fun _ _ => hB.preimage (continuous_id.sub continuous_const))).preimage
      (continuous_id.sub continuous_const)
  have hYV : periodize Y ⊆ V := by
    intro x hx
    obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,show y + latticeVector n - latticeVector n ∈ ⋃ i ∈ F, near i by
      rw [add_sub_cancel_right]; exact hF hy⟩
  have zero : EqOn χ (fun _ => 0) V := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp hn
    have e : χ (x - latticeVector n) = 0 := Finset.prod_eq_zero hy (h0 he)
    simpa only [sub_add_cancel] using (per n (x - latticeVector n)).trans e
  have hs : tsupport χ ⊆ Vᶜ :=
    closure_minimal (fun _ hx h => hx (zero h)) hV.isClosed_compl
  refine ⟨χ,U,V,smooth,per,bounds,hU,hKU,unit,hV,hYV,zero,hs.trans (compl_subset_compl.mpr hYV),?_⟩
  intro x hx y hy
  rintro ⟨n,hn⟩
  exact translated_one_excludes_far per hU unit n
    (show y + latticeVector n ∈ U by rw [hn,add_sub_cancel]; exact hKU hx) hy

end FractalPaper.Bands
