import FractalPaper.WakeCross
import FractalPaper.BandRetained

/-! The retained family below one root. Every retained packet keeps the
children on the middle layer of each main plane. The family is the image of
the original numbering, so nothing is changed in the solution. -/

open Set TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Bands.Realization
noncomputable section

set_option maxHeartbeats 750000

open Handover

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

variable (h : Realization a Hv f t c) (o : (h.seq 0).labels.Index)

/-- The grid that produces generation j+1. -/
abbrev G (_ : Realization a Hv f t c) (j : ℕ) : Grid := grids a c j

def child (j : ℕ) (x : (h.seq j).labels.Index × Fin ((h.G j).m * (h.G j).P)) :
    (h.seq (j+1)).labels.Index := (h.built.edge j).e (x.1,(h.G j).keep x.2)

theorem child_injective (j : ℕ) : Function.Injective (h.child j) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((h.built.edge j).e.injective e)
  exact Prod.ext h₁ ((h.G j).keep.injective h₂)

def kept : ∀ j, Finset (h.seq j).labels.Index
  | 0 => {o}
  | j+1 => (kept j ×ˢ Finset.univ).map ⟨h.child j,h.child_injective j⟩

variable {o} {j : ℕ}

theorem mem_kept {w : (h.seq (j+1)).labels.Index} (hw : w ∈ h.kept o (j+1)) :
    ∃ i ∈ h.kept o j, ∃ k, h.child j (i,k) = w := by
  rw [kept,Finset.mem_map] at hw
  obtain ⟨⟨i,k⟩,hi,e⟩ := hw
  exact ⟨i,(Finset.mem_product.mp hi).1,k,e⟩

theorem kept_card (j : ℕ) :
    (h.kept o (j+1)).card = (h.kept o j).card * ((h.G j).m * (h.G j).P) := by
  rw [kept,Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin]

theorem kept_pos (j : ℕ) : 1 ≤ (h.kept o j).card := by
  induction j with
  | zero => exact (Finset.card_singleton o).ge
  | succ j ih =>
    rw [h.kept_card]
    exact Nat.mul_pos ih (Nat.mul_pos (h.G j).hm (h.G j).hP)

theorem kept_root : ∀ j, ∀ w ∈ h.kept o j, FromRoot (h.seq 0).stage o (h.seq j).stage w
  | 0, w, hw => by
    rw [Finset.mem_singleton.mp hw]
    exact .root
  | j+1, w, hw => by
    obtain ⟨i,hi,k,rfl⟩ := h.mem_kept hw
    exact (h.built.edge j).origin (kept_root j i hi) _

theorem child_near (i : (h.seq j).labels.Index) (k) :
    ‖(h.seq (j+1)).labels.z (h.child j (i,k)) - (h.seq j).labels.z i‖ ≤ ρ p₀ u W j/8 :=
  ((h.built.edge j).placed i).near _

theorem kept_near : ∀ j, ∀ w ∈ h.kept o j,
    ‖(h.seq j).labels.z w - (h.seq 0).labels.z o‖ ≤ (ρ p₀ u W 0 - ρ p₀ u W j)/7
  | 0, w, hw => by
    rw [Finset.mem_singleton.mp hw,sub_self,sub_self,norm_zero,zero_div]
  | j+1, w, hw => by
    obtain ⟨i,hi,k,rfl⟩ := h.mem_kept hw
    have := norm_sub_le_norm_sub_add_norm_sub ((h.seq (j+1)).labels.z (h.child j (i,k)))
      ((h.seq j).labels.z i) ((h.seq 0).labels.z o)
    linarith only [this,h.child_near i k,kept_near j i hi,a.step j,radius_pos p₀ u W j,
      radius_pos p₀ u W (j+1)]

theorem kept_root_near {w : (h.seq j).labels.Index} (hw : w ∈ h.kept o j) :
    ‖(h.seq j).labels.z w - (h.seq 0).labels.z o‖ ≤ ρ p₀ u W 0 := by
  linarith only [h.kept_near j w hw,radius_pos p₀ u W j,radius_pos p₀ u W 0]

include a in
theorem _root_.FractalPaper.Bands.Schedule.radius_anti {i j : ℕ} (hij : i ≤ j) :
    ρ p₀ u W j ≤ ρ p₀ u W i :=
  antitone_nat_of_succ_le (fun n => by
    linarith only [a.step n,radius_pos p₀ u W (n+1)]) hij

/-- A label determines the packet and the lattice translate. -/
theorem nearest {i i' : (h.seq j).labels.Index} {n n' : Fin 3 → ℤ}
    (close : ‖((h.seq j).labels.z i + (2*π) • latticeVector n) -
      ((h.seq j).labels.z i' + (2*π) • latticeVector n')‖ ≤ ρ p₀ u W j) : i = i' ∧ n = n' := by
  have hr := radius_pos p₀ u W j
  have e : ((h.seq j).labels.z i + (2*π) • latticeVector n) -
      ((h.seq j).labels.z i' + (2*π) • latticeVector n') =
      (h.seq j).labels.z i - (h.seq j).labels.z i' + (2*π) • latticeVector (n-n') := by
    rw [show latticeVector (n-n') = latticeVector n - latticeVector n' by
      ext l; simp [latticeVector],smul_sub]
    abel
  rw [e] at close
  have same : i = i' := by
    by_contra ne
    linarith only [close,separation (h.seq j).stage i i' ne (n-n'),hr]
  refine ⟨same,?_⟩
  subst same
  by_contra ne
  rw [sub_self,zero_add] at close
  linarith only [close,lattice_norm (sub_ne_zero.mpr ne),a.radius_small j,Real.pi_gt_three]

/-- The normal frame of a parent, with its exact arithmetic progression. -/
theorem normal_frame (j : ℕ) (i : (h.seq j).labels.Index) :
    ∃ (e : Vec3) (d : ℝ), ‖e‖ = 1 ∧ (h.seq j).stage.cov i = ‖(h.seq j).stage.cov i‖ • e ∧
      ρ p₀ u W j/64 ≤ (h.G j).m*d ∧ (h.G j).m*d ≤ ρ p₀ u W j/32 ∧
      32*ρ p₀ u W (j+1) ≤ d ∧ ∀ k, ∃ p : ℤ,
        ⟪e,(h.seq (j+1)).labels.z (h.child j (i,k)) - (h.seq j).labels.z i⟫_ℝ = p*d := by
  have pl := (h.built.edge j).placed i
  obtain ⟨e,he,eq⟩ := pl.grid
  have b := Layers.mainStep_bounds (h.G j).hm pl.period_pos pl.fit
  have F := (a.admissible j (c j)).fits a pl.period_pos pl.fit
  refine ⟨e 0,_,e.norm_eq_one 0,he,b.1,b.2,?_,fun k => ?_⟩
  · have h₁ := F.gap
    have h₂ := F.layer
    refine (?_ : 32*ρ p₀ u W (j+1) ≤ 2*(a.grid j (c j)).b).trans ?_
    · linarith only [h₂]
    · exact (le_div_iff₀' zero_lt_two).mp h₁
  · obtain ⟨⟨p,q⟩,rfl⟩ := (finProdFinEquiv (m := (h.G j).m) (n := (h.G j).P)).surjective k
    refine ⟨(p.val:ℤ) - ((h.G j).m/2:ℕ),?_⟩
    have at_child := congrFun eq ((h.G j).keep (finProdFinEquiv (p,q)))
    rw [child,at_child,Grid.keep_proj,centre]
    push_cast
    rfl

end
end FractalPaper.Bands.Realization
