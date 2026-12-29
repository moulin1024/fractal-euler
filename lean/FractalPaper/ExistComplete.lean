import FractalPaper.ExistEval

/-! Completeness of the smooth periodic fields: a sequence that is Cauchy in
every order converges in every order. The limit is read off from the smooth
evaluation functionals. -/

open MeasureTheory Set TorusEuler Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Exist

noncomputable section

/-- Cauchy in every order. -/
def Cau (u : ℕ → X) : Prop :=
  ∀ m, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, nm m (u n - u k) ≤ ε

theorem Cau.partial {u : ℕ → X} (h : Cau u) (i : Fin 3) : Cau fun n => dd i (u n) := fun m ε hε => by
  obtain ⟨N, hN⟩ := h (m + 1) ε hε
  refine ⟨N, fun n hn k hk => ?_⟩
  rw [← map_sub]
  exact (nm_dd_le m i _).trans (hN n hn k hk)

/-- The limit as a functional on the dual of one order. -/
theorem Cau.exists_functional {u : ℕ → X} (h : Cau u) (m : ℕ) :
    ∃ Φ : (H m →L[ℝ] Vec3) →L[ℝ] Vec3, ∀ L : H m →L[ℝ] Vec3,
      Tendsto (fun n => L (toH m (u n))) atTop (𝓝 (Φ L)) := by
  have h1 : CauchySeq fun n => toH m (u n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := h m (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (hN n hn k hk).trans_lt (half_lt_self hε)
  have h2 := h1.map (ContinuousLinearMap.apply ℝ Vec3 :
    H m →L[ℝ] (H m →L[ℝ] Vec3) →L[ℝ] Vec3).uniformContinuous
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete h2
  exact ⟨Φ, fun L => ((ContinuousLinearMap.apply ℝ Vec3 L).continuous.tendsto Φ).comp hΦ⟩

theorem Cau.exists_pointwise {u : ℕ → X} (h : Cau u) : ∃ U : X,
    (∀ x, Tendsto (fun n => (u n : Vec3 → Vec3) x) atTop (𝓝 ((U : Vec3 → Vec3) x))) ∧
    ∀ i x, Tendsto (fun n => (dd i (u n) : Vec3 → Vec3) x) atTop (𝓝 ((dd i U : Vec3 → Vec3) x)) := by
  choose Φ hΦ using h.exists_functional
  let U : Vec3 → Vec3 := fun x => Φ 2 (ev 0 x)
  have hU (x : Vec3) : Tendsto (fun n => (u n : Vec3 → Vec3) x) atTop (𝓝 (U x)) := hΦ 2 (ev 0 x)
  have e (k : ℕ) : U = fun x => Φ (k + 2) (ev k x) :=
    funext fun x => tendsto_nhds_unique (hU x) (hΦ (k + 2) (ev k x))
  have hs : ContDiff ℝ ∞ U := contDiff_infty.mpr fun k => by
    rw [e (k + 1)]
    exact (Φ (k + 1 + 2)).contDiff.comp (contDiff_ev k)
  have hp : SpatiallyPeriodic U := fun n x => by
    refine tendsto_nhds_unique (hU _) ((hU x).congr fun k => ?_)
    exact (periodic_field (u k) n x).symm
  refine ⟨⟨U, hs, hp⟩, hU, fun i x => ?_⟩
  have hd : HasFDerivAt U ((Φ 4).comp (evD 1 x)) x := by
    rw [e 2]
    exact (Φ 4).hasFDerivAt.comp x (hasFDerivAt_ev 0 x)
  change Tendsto _ _ (𝓝 (fderiv ℝ U x (EuclideanSpace.single i 1)))
  rw [hd.fderiv]
  refine (hΦ 4 (evD 1 x (EuclideanSpace.single i 1))).congr fun n => ?_
  exact evD_apply 1 x _ (u n)

theorem Cau.tendsto_nm (m : ℕ) : ∀ {u : ℕ → X} {U : X}, Cau u →
    (∀ x, Tendsto (fun n => (u n : Vec3 → Vec3) x) atTop (𝓝 ((U : Vec3 → Vec3) x))) →
    Tendsto (fun n => nm m (u n - U)) atTop (𝓝 0) := by
  induction m with
  | zero =>
    intro u U h hU
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hc := cS_pos
    obtain ⟨N, hN⟩ := h 2 (ε / (2 * cS)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (nm_nonneg _ _)]
    refine lt_of_le_of_lt (nm_zero_le_of_sup fun x => ?_) (half_lt_self hε)
    have h1 : Tendsto (fun k => ‖(u n : Vec3 → Vec3) x - (u k : Vec3 → Vec3) x‖) atTop
        (𝓝 ‖(u n : Vec3 → Vec3) x - (U : Vec3 → Vec3) x‖) := (tendsto_const_nhds.sub (hU x)).norm
    refine le_of_tendsto h1 (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
    refine (sup_le (u n - u k) x).trans ((mul_le_mul_of_nonneg_left (hN n hn k hk) hc.le).trans_eq ?_)
    field_simp
  | succ m ih =>
    intro u U h hU
    obtain ⟨V, hV, hVd⟩ := h.exists_pointwise
    have e : V = U := field_ext fun x => tendsto_nhds_unique (hV x) (hU x)
    rw [e] at hVd
    have h1 := (ih h hU).add (tendsto_finsetSum Finset.univ fun i _ => ih (h.partial i) (hVd i))
    simp only [Finset.sum_const_zero, add_zero] at h1
    refine squeeze_zero (fun n => nm_nonneg _ _) (fun n => ?_) h1
    refine (nm_succ_le m _).trans_eq ?_
    simp only [map_sub]

theorem Cau.exists_limit {u : ℕ → X} (h : Cau u) :
    ∃ U : X, ∀ m, Tendsto (fun n => nm m (u n - U)) atTop (𝓝 0) := by
  obtain ⟨U, hU, _⟩ := h.exists_pointwise
  exact ⟨U, fun m => h.tendsto_nm m hU⟩

end

end FractalPaper.Exist
