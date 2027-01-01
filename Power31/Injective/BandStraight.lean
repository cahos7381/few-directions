/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandBridge

/-!
# Affine rigidity for unbounded stationary heights in any open velocity band

Derived from the corresponding simultaneous-crossing lemma of Few Directions 0.4.0.
The change is that a common bound on the heights is needed only at the four
clusters of witnesses. Marks at other particles are unrestricted.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich.Bands

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ} {Γ : Set ℤ}

theorem BandRow.no_stars (h : BandRow Γ g v u τ z c) (hδ : 0 < δ) (hA : 0 < A) :
    ∀ᶠ m in atTop, ¬MarkedStars Γ v z δ (A*m) (2*m) := by
  obtain ⟨W,C,hW,hc⟩ := h.scope hδ
  let α := 2*A+1
  let K := pairCut α
  let q := α^4
  have hw := mul_pos hW hA
  obtain ⟨B,hB⟩ := h.regular 0 (W*A*K)
  let M := 2*B+1+K
  obtain ⟨L,_,hfew⟩ := configuration_few q W M
  let f := cutoff q W M
  have hf : 0 < f := Nat.succ_pos _
  have hs := h.regular.bounds hW B C f hf
  have hp := h.plots (18*α^2+(L+4*q)) L
  filter_upwards [(grows hA).eventually hc,(grows hw).eventually hB,(grows hA).eventually hs,
    (grows hA).eventually hp,(grows hA).eventually (eventually_ge_atTop (LineBound.limit 2 L)),
    eventually_ge_atTop (K*(2*B+1)),eventually_ge_atTop 1] with m h₁ h₂ h₃ h₄ h₅ h₆ hm hstar
  obtain ⟨Q,F,J,hi,hr,hb,hj,hfree⟩ := h₄
  let n := A*m
  let N := W*n
  let P := (Tail.axis n).image Q
  have hP : P.card = 2*n+1 := by
    rw [show P = _ from rfl,card_image_of_injOn hi,Tail.size_axis]
  have h₇ : K*(unusual τ c 0 B N).card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hw
    simp only [mul_assoc] at h₂ ⊢
    exact h₂.le
  have hcount : 2*n+1 ≤ α*m := by
    unfold α n
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hrare : (rare (Tail.axis n) Q K m).card < m := by
    apply rare_small hi hb (A:=α)
    · rw [Tail.size_axis]
      rw [add_mul] at hj
      omega
    rw [Tail.size_axis]
    exact hcount
  have hpass : BandBridge Γ g v u τ z c δ n N B C (n/f) Q F :=
    ⟨h,hδ,h₁,hi,hr,h₃⟩
  obtain ⟨D,hD,hconfig,hlight⟩ := hpass.extract hstar hrare h₇ h₆
  have hmenu : ∀ p ∈ Incidence.dictionary τ c B C N, (menu τ c B C N F p).card ≤ M :=
    fun _ hp => (menu_size hp).trans (Nat.le_add_right ..)
  have hdict : (Incidence.dictionary τ c B C N).card ≤ W*P.card := by
    rw [hP]
    apply (dict_size ..).trans
    unfold N
    rw [mul_add,mul_one,mul_left_comm W 2]
    omega
  have hj' : (L+4*q)*J < P.card := by
    rw [hP]
    rw [add_mul (18*α^2)] at hj
    exact lt_of_le_of_lt (Nat.le_add_left ..) hj
  have hl : LineBound.limit 2 L < P.card := hP ▸ (show LineBound.limit 2 L < 2*n+1 by omega)
  have ha : cutoff q W M * (n/f) ≤ P.card := by rw [hP];exact cap q W M n
  have hlight' : ∀ w ∈ D, light P M w := by
    intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := hlight w hw
    have hh : K ≤ M := Nat.le_add_left ..
    exact ⟨le_trans h₁ hh,le_trans h₂ hh,le_trans h₃ hh⟩
  have hfinal := hfew hb hj' hl hfree hmenu hdict ha hconfig hlight'
  apply hfinal.not_ge
  rw [hP]
  exact (Incidence.power A hm).trans (Nat.mul_le_mul_left q hD)

open Topology MeasureTheory

/-- A lift only required on the open locus U can be tested locally. -/
def OnPatch (U : Set Point) (v z : ℤ → ℝ) :=
  ∃ a b : ℝ, ∀ i, marks v z i ∈ U → z i = a*v i + b

theorem another {U : Set Point} (ho : IsOpen U) (hr : Returns (marks v z))
    (S : Finset ℤ) (hi : marks v z i ∈ U) : ∃ j, marks v z j ∈ U ∧ j ∉ S := by
  obtain ⟨k,hk,he⟩ := hr i _ (ho.mem_nhds hi)
  obtain ⟨n,hn,hc⟩ := (he.and (eventually_gt_atTop (k*S.card))).exists
  by_contra! hf
  have hsub : members (marks v z) U n ⊆ S :=
    fun j hj => hf j (mem_filter.mp hj).2
  exact hc.not_ge (hn.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

theorem patch_fan {U : Set Point} (ho : IsOpen U) (hr : Returns (marks v z))
    (hv : Injective v) (hn : ¬OnPatch U v z) :
    ∃ a b d e, marks v z a ∈ U ∧ marks v z b ∈ U ∧
      marks v z d ∈ U ∧ marks v z e ∈ U ∧
      Fan 0 (marks v z a) (marks v z b) (marks v z d) (marks v z e) := by
  have h₀ : ∃ a, marks v z a ∈ U := by
    by_contra! he
    exact hn ⟨0,0,fun a ha => (he a ha).elim⟩
  obtain ⟨a,ha⟩ := h₀
  obtain ⟨b,hb,he⟩ := another ho hr {a} ha
  have hab : a ≠ b := fun h => he (mem_singleton.mpr h.symm)
  have h₁ : ∃ d, marks v z d ∈ U ∧ a ≠ d ∧ b ≠ d ∧ sight v z a b ≠ sight v z a d := by
    by_contra! hx
    apply hn
    refine ⟨sight v z a b,z a-sight v z a b*v a,fun d hd => ?_⟩
    by_cases had : a=d
    · rw [←had];ring
    have hs : sight v z a b = sight v z a d := by
      by_cases hbd : b=d
      · rw [hbd]
      exact hx d hd had hbd
    rw [hs]
    linear_combination -(sight_mul hv z had)
  obtain ⟨d,hd,had,hbd,ht⟩ := h₁
  obtain ⟨e,he,hh⟩ := another ho hr {a,b,d} ha
  simp only [mem_insert,mem_singleton,not_or] at hh
  have hae := Ne.symm hh.1
  have hbe := Ne.symm hh.2.1
  have hde := Ne.symm hh.2.2
  by_cases h : sight v z a b = sight v z a e
  · exact ⟨d,a,b,e,hd,ha,hb,he,move_center hv hab had hbd hae hbe hde ht h⟩
  by_cases h' : sight v z a d = sight v z a e
  · exact ⟨b,a,d,e,hb,ha,hd,he,move_center hv had hab hbd.symm hae hde hbe ht.symm h'⟩
  exact ⟨a,b,d,e,ha,hb,hd,he,open_gap hv _ hab,open_gap hv _ had,open_gap hv _ hae,
    open_gap hv _ hbd,open_gap hv _ hbe,open_gap hv _ hde,ht,h,h'⟩

private theorem inside₀ {X : Set Point} {n : ℕ} {s : ℤ → Point}
    (h : i ∈ members s X n) : s i ∈ X :=
  (mem_filter.mp h).2

private theorem inside {X Y : Set Point} {n : ℕ} {s : ℤ → Point}
    (h : i ∈ members s (X ∩ Y) n) : s i ∈ X ∧ s i ∈ Y :=
  inside₀ h

theorem on_patch {U : Set Point} (ho : IsOpen U) (hr : Returns (marks v z))
    (hv : Injective v) (hu : UnitGrowth u) (ht : UnitGrowth τ)
    (hmeet : ∀ i j, i ≠ j → u j-u i = τ (g i j)*(v j-v i))
    (hz : ∀ i j, marks v z i ∈ U → marks v z j ∈ U → i ≠ j →
      z j-z i = c (g i j)*(v j-v i))
    (hc : Regular τ c) (hp : Plots g) : OnPatch U v z := by
  by_contra hn
  obtain ⟨a,b,d,e,ha,hb,hd,he,hf⟩ := patch_fan ho hr hv hn
  let M := |z a| + |z b| + |z d| + |z e| + 1
  let G : Set Point := U ∩ {w | |w.2| < M}
  let R : Set ℤ := {i | marks v z i ∈ G}
  have hG : IsOpen G := ho.inter (isOpen_lt continuous_snd.abs continuous_const)
  have hrow : BandRow R g v u τ z c :=
    ⟨hv,hu,ht,hmeet,fun i j hi hj => hz i j hi.1 hj.1,⟨M,fun i hi => le_of_lt hi.2⟩,hc,hp⟩
  have ha' : marks v z a ∈ G := ⟨ha,show |z a| < M by unfold M; linarith [abs_nonneg (z b),abs_nonneg (z d),abs_nonneg (z e)]⟩
  have hb' : marks v z b ∈ G := ⟨hb,show |z b| < M by unfold M; linarith [abs_nonneg (z a),abs_nonneg (z d),abs_nonneg (z e)]⟩
  have hd' : marks v z d ∈ G := ⟨hd,show |z d| < M by unfold M; linarith [abs_nonneg (z a),abs_nonneg (z b),abs_nonneg (z e)]⟩
  have he' : marks v z e ∈ G := ⟨he,show |z e| < M by unfold M; linarith [abs_nonneg (z a),abs_nonneg (z b),abs_nonneg (z d)]⟩
  obtain ⟨δ,hδ,X,hx,U,hu,Y,hy,Z,hz,hs⟩ := hf.neighborhoods
  obtain ⟨k₁,h₁⟩ := many hr (inter_mem hx (hG.mem_nhds ha'))
  obtain ⟨k₂,h₂⟩ := many hr (inter_mem hu (hG.mem_nhds hb'))
  obtain ⟨k₃,h₃⟩ := many hr (inter_mem hy (hG.mem_nhds hd'))
  obtain ⟨k₄,h₄⟩ := many hr (inter_mem hz (hG.mem_nhds he'))
  let A := 1+k₁+k₂+k₃+k₄
  have hpos : 0 < A := by unfold A;omega
  have hm := (grows (show 0 < 2 by decide)).eventually
    ((h₁ A hpos (by unfold A;omega)).and ((h₂ A hpos (by unfold A;omega)).and
    ((h₃ A hpos (by unfold A;omega)).and (h₄ A hpos (by unfold A;omega)))))
  obtain ⟨m,hn',hx',hu',hy',hz'⟩ := ((hrow.no_stars hδ (mul_pos hpos (show 0 < 2 by decide))).and hm).exists
  rw [mul_assoc] at hn'
  apply hn'
  refine ⟨_,_,_,_,hx',hu',hy',hz',fun _ h => (inside h).2,
    fun _ h => (inside h).2,fun _ h => (inside h).2,fun _ h => (inside h).2,?_⟩
  intro i hi j hj k hk l hl
  exact hs _ (inside hi).1 _ (inside hj).1 _ (inside hk).1 _
    (inside hl).1

theorem stationary_on_patch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℤ → ℤ → ℤ} {v u τ z c : Ω → ℤ → ℝ}
    {U : Set Point} (ho : IsOpen U)
    (h : PhysicalLaw μ g)
    (hv : ∀ᵐ x ∂μ, Injective (v x)) (hu : ∀ᵐ x ∂μ, UnitGrowth (u x))
    (he : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → u x j-u x i = τ x (g x i j)*(v x j-v x i))
    (hz : ∀ᵐ x ∂μ, ∀ i j, marks (v x) (z x) i ∈ U → marks (v x) (z x) j ∈ U → i ≠ j →
      z x j-z x i = c x (g x i j)*(v x j-v x i))
    (ht : ClockLaw μ τ c)
    (hm : ∀ i, Measurable (fun x => marks (v x) (z x) i))
    (hs : ∀ t : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ᵐ x ∂μ, ∀ i, marks (v (T x)) (z (T x)) i = marks (v x) (z x) (t+i)) :
    ∀ᵐ x ∂μ, OnPatch U (v x) (z x) := by
  filter_upwards [hv,hu,ht.growth,he,hz,ht.routine,h.plots,
    returns (p := fun x => marks (v x) (z x)) hm hs] with x hi h₁ h₂ he hz hr hp hh
  exact on_patch ho hh hi h₁ h₂ he hz hr hp

end Directions.BandGap.Lift.Rich.Bands
