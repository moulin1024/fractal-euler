import FractalPaper.ConeBridge
import FractalPaper.ConeConsequences

/-! Endpoint extension by common backward translations. Distances of
pairs are preserved exactly, even when only one time equals the endpoint.
The cone identifies the singular values without prescribing the extension
at other terminal points. -/
open Filter Set TorusEuler
open InnerProductSpace
open NormedSpace (normalize)
open scoped Topology

namespace FractalPaper

variable {E F : Type*} [MetricSpace E] [MetricSpace F] {f : E → F} {S : Set E}

theorem LogModulus.uniformContinuousOn (hf : LogModulus f S) : UniformContinuousOn f S := by
  obtain ⟨r,hr,w,_,lim,_,_,bound⟩ := hf.dini
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (lim.eventually (gt_mem_nhds he))
  refine ⟨min r δ,lt_min hr.1 hδ,?_⟩
  intro x hx y hy d
  rcases eq_or_ne x y with rfl | ne
  · simpa using he
  obtain ⟨dr,dd⟩ := lt_min_iff.mp d
  have pos := dist_pos.mpr ne
  exact (bound x hx y hy pos dr).trans_lt (small (show dist x y ∈ Ioo 0 δ from ⟨pos,dd⟩))

/-- The extension is fixed by the limits along the approximating
isometries. These limits exist by completeness. -/
theorem LogModulus.extend_isometries [CompleteSpace F] [Nonempty F]
    (hf : LogModulus f S) {V : Set E} (τ : E → ℕ → E)
    (lim : ∀ x, Tendsto (τ x) atTop (𝓝 x))
    (inside : ∀ x ∈ V, ∀ᶠ n in atTop, τ x n ∈ S)
    (isom : ∀ x y n, dist (τ x n) (τ y n) = dist x y) :
    ∃ g : E → F, LogModulus g V ∧
      (∀ x ∈ V, Tendsto (fun n => f (τ x n)) atTop (𝓝 (g x))) ∧
      ∀ x ∈ V, x ∈ S → g x = f x := by
  let g x := limUnder atTop (fun n => f (τ x n))
  have uni := hf.uniformContinuousOn
  have conv (x : E) (hx : x ∈ V) : Tendsto (fun n => f (τ x n)) atTop (𝓝 (g x)) := by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨δ,hd,close⟩ := Metric.uniformContinuousOn_iff.mp uni ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (inside x hx)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (lim x).cauchySeq δ hd
    exact ⟨max N M,fun i hi j hj =>
      close _ (hN i (le_of_max_le_left hi)) _ (hN j (le_of_max_le_left hj))
        (hM i (le_of_max_le_right hi) j (le_of_max_le_right hj))⟩
  refine ⟨g,hf.of_pair_limits ?_,conv,?_⟩
  · intro x hx y hy _
    refine ⟨τ x,τ y,conv x hx,conv y hy,?_⟩
    filter_upwards [inside x hx,inside y hy] with n a b
    exact ⟨a,b,isom x y n⟩
  · intro x hx hs
    have path := tendsto_nhdsWithin_iff.mpr ⟨lim x,inside x hx⟩
    exact tendsto_nhds_unique (conv x hx) ((uni.continuousOn x hs).tendsto.comp path)

/-- Both lower bounds follow from the cone on an open neighborhood
that may be selected before any logarithmic exponent. -/
theorem Limits.TerminalCone.neighborhood {T : ℝ} {u X : Velocity} {S : Set Vec3}
    {a k : Vec3 → Vec3} (cone : TerminalCone u X T S a k)
    (frame : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y,a y⟫_ℝ = 0) :
    ∃ O : Set (ℝ × Vec3), IsOpen O ∧ {T} ×ˢ (X T '' S) ⊆ O ∧
      ∀ b ∈ O ∩ (Ico 0 T ×ˢ univ), 1 ≤ ‖fderiv ℝ (u b.1) b.2‖ ∧
        1 / 2 ≤ ‖curlOfDerivative (normalize (fderiv ℝ (u b.1) b.2))‖ := by
  obtain ⟨r,hr,near⟩ := cone.uniform_limits frame one_pos
    (by norm_num : (0:ℝ) < 1 / 2)
  obtain ⟨δ,hd,ok⟩ := Metric.mem_nhdsWithin_iff.mp near
  let W := ⋃ α ∈ S, Metric.ball (X T α) r
  have hw : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  refine ⟨Metric.ball T δ ×ˢ W,Metric.isOpen_ball.prod hw,?_,?_⟩
  · rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = T at ht
    obtain ⟨α,hα,rfl⟩ := hy
    exact ⟨ht.symm ▸ Metric.mem_ball_self hd,mem_iUnion₂.mpr ⟨α,hα,Metric.mem_ball_self hr⟩⟩
  · intro b hb
    obtain ⟨α,hα,hx⟩ := mem_iUnion₂.mp hb.1.2
    have e := ok (show b.1 ∈ Metric.ball T δ ∩ Iio T from
      ⟨hb.1.1,hb.2.1.2⟩) α hα b.2 hx
    refine ⟨e.1,?_⟩
    rw [norm_curl_normalize]
    change 1 / 2 ≤ ‖curl (u b.1) b.2‖ / ‖fderiv ℝ (u b.1) b.2‖
    linarith only [(abs_lt.mp e.2.2.2.2).1]

namespace Bands
noncomputable section

private def back (z : ℝ × Vec3) (n : ℕ) := (z.1 - (sliceIndex n)⁻¹,z.2)

private theorem back_limit (z : ℝ × Vec3) : Tendsto (back z) atTop (𝓝 z) := by
  have ht := (tendsto_const_nhds (x := z.1)).sub sliceIndex_inv_tendsto
  rw [sub_zero] at ht
  exact ht.prodMk_nhds tendsto_const_nhds

private theorem back_dist (z w : ℝ × Vec3) (n : ℕ) : dist (back z n) (back w n) = dist z w := by
  simp only [back,Prod.dist_eq,Real.dist_eq]
  rw [show z.1 - (sliceIndex n)⁻¹ - (w.1 - (sliceIndex n)⁻¹) = z.1 - w.1 by ring]

private theorem back_mem {T : ℝ} {U : Set (ℝ × Vec3)} (ho : IsOpen U) :
    ∀ z ∈ (U ∩ (Ioi 0 ×ˢ univ)) ∩ (Icc 0 T ×ˢ univ),
      ∀ᶠ n in atTop, back z n ∈ U ∩ (Ico 0 T ×ˢ univ) := by
  intro z hz
  have pos : 0 < z.1 := hz.1.2.1
  filter_upwards [(back_limit z).eventually (ho.eventually_mem hz.1.1),
    sliceIndex_inv_tendsto.eventually (gt_mem_nhds pos)] with n mem small
  exact ⟨mem,⟨sub_nonneg.mpr small.le,(sub_lt_self _ (inv_pos.mpr
    (sliceIndex_pos n))).trans_le hz.2.1.2⟩,mem_univ _⟩

private theorem back_end (T : ℝ) (y : Vec3) :
    Tendsto (back (T,y)) atTop ((𝓝[<] T) ×ˢ 𝓝 y) := by
  have lim : Tendsto (fun n => T - (sliceIndex n)⁻¹) atTop (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(back_limit (T,y)).fst_nhds,Eventually.of_forall ?_⟩
    exact fun n => sub_lt_self _ (inv_pos.mpr (sliceIndex_pos n))
  exact lim.prodMk tendsto_const_nhds

namespace Sample

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
    (s : Sample p₀ W w z D n)
local notation "Y" => s.X s.duration '' s.labels
local notation "G" => (fun b : ℝ × Vec3 => fderiv ℝ (s.U (Prod.fst b)) (Prod.snd b))

private theorem back_gradient {y : Vec3} (hy : y ∈ Y) :
    Tendsto (fun n => ‖G (back (s.duration,y) n)‖) atTop atTop := by
  obtain ⟨α,hα,rfl⟩ := hy
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨r,hr,near⟩ := s.cone.uniform_limits s.frame
    (by positivity : 0 < max R 1) one_pos
  filter_upwards [(back_end s.duration (s.X s.duration α)).fst.eventually near] with n hn
  exact (le_max_left R 1).trans (hn α hα (s.X s.duration α) (by rwa [dist_self])).1

variable {U : Set (ℝ × Vec3)}
local notation "V₀" => U ∩ Set.prod (Ico 0 s.duration) (univ : Set Vec3)

/-- It suffices to bound the two fields on the half-open time slab.
The open neighborhood can be restricted to positive times, since the
terminal time is positive. -/
theorem neighborhoodModulus (ho : IsOpen U) (covers : {s.duration} ×ˢ Y ⊆ U)
    (large : ∀ b ∈ V₀, 1 ≤ ‖G b‖)
    (ratio : ∃ c > (0:ℝ), ∀ b ∈ V₀, c ≤ ‖curlOfDerivative (normalize (G b))‖)
    (hp : LogModulus (fun b => normalize (G b)) V₀)
    (hj : LogModulus (fun b => ‖G b‖⁻¹) V₀) :
    NeighborhoodModulus s.U s.duration Y s.A s.K := by
  let O := U ∩ (Ioi 0 ×ˢ univ)
  let V := O ∩ (Icc 0 s.duration ×ˢ univ)
  have covers' : {s.duration} ×ˢ Y ⊆ O := by
    rintro ⟨t,y⟩ b
    have eq : t = s.duration := b.1
    exact ⟨covers b,show 0 < t by rw [eq]; exact s.time_pos,mem_univ _⟩
  have inside : ∀ z ∈ V, ∀ᶠ n in atTop, back z n ∈ V₀ := back_mem ho
  obtain ⟨P,mp,limP,preP⟩ := hp.extend_isometries back back_limit inside back_dist
  obtain ⟨J,mj,limJ,preJ⟩ := hj.extend_isometries back back_limit inside back_dist
  refine ⟨O,P,J,ho.inter (isOpen_Ioi.prod isOpen_univ),covers',?_,?_,mp,mj,?_,?_⟩
  · intro y hy
    have mem : (s.duration,y) ∈ V :=
      ⟨covers' ⟨rfl,hy⟩,right_mem_Icc.mpr s.time_pos.le,mem_univ _⟩
    exact ⟨tendsto_nhds_unique (limP _ mem)
        ((s.joint_limits hy).2.1.comp (back_end s.duration y)),
      tendsto_nhds_unique (limJ _ mem) (s.back_gradient hy).inv_tendsto_atTop⟩
  · intro b hb ht
    have now : b ∈ V₀ := ⟨hb.1,ht,mem_univ _⟩
    have here : b ∈ V := ⟨hb,Ico_subset_Icc_self ht,mem_univ _⟩
    exact ⟨one_pos.trans_le (large b now),preP b here now,preJ b here now⟩
  · intro b hb
    refine le_of_tendsto (limJ b hb).abs ?_
    filter_upwards [inside b hb] with n hn
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (large _ hn)
  · obtain ⟨c,pos,lower⟩ := ratio
    refine ⟨c,pos,?_⟩
    intro b hb
    exact ge_of_tendsto (continuous_curlOfDerivative.continuousAt.tendsto.comp
      (limP b hb)).norm ((inside b hb).mono fun _ hn => lower _ hn)

/-- Both lower bounds follow from the cone on an open neighborhood
that may be selected before any logarithmic exponent. -/
theorem cone_neighborhood :
    ∃ O : Set (ℝ × Vec3), IsOpen O ∧ {s.duration} ×ˢ Y ⊆ O ∧
      ∀ b ∈ O ∩ (Ico 0 s.duration ×ˢ univ), 1 ≤ ‖G b‖ ∧
        1 / 2 ≤ ‖curlOfDerivative (normalize (G b))‖ :=
  s.cone.neighborhood s.frame

/-- The two logarithmic estimates alone suffice on any open neighborhood. -/
theorem neighborhoodModulus_of_logs (ho : IsOpen U) (covers : {s.duration} ×ˢ Y ⊆ U)
    (hp : LogModulus (fun b => normalize (G b)) V₀)
    (hj : LogModulus (fun b => ‖G b‖⁻¹) V₀) :
    NeighborhoodModulus s.U s.duration Y s.A s.K := by
  obtain ⟨O,op,mem,lower⟩ := s.cone_neighborhood
  have restrict {B : Type} [PseudoMetricSpace B] {g : ℝ × Vec3 → B}
      (h : LogModulus g V₀) :
      LogModulus g ((U ∩ O) ∩ (Ico 0 s.duration ×ˢ univ)) := by
    intro m hm
    obtain ⟨C,hC,r,hr,bound⟩ := h m hm
    exact ⟨C,hC,r,hr,fun x hx y hy => bound x ⟨hx.1.1,hx.2⟩ y ⟨hy.1.1,hy.2⟩⟩
  exact s.neighborhoodModulus (ho.inter op) (subset_inter covers mem)
    (fun b hb => (lower b ⟨hb.1.2,hb.2⟩).1)
    ⟨1/2,by norm_num,fun b hb => (lower b ⟨hb.1.2,hb.2⟩).2⟩ (restrict hp) (restrict hj)

end Sample

end
end Bands
end FractalPaper
