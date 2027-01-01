/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverSelect

/-!
# A typical sample admits readbacks for arbitrary finite ratio lists

The line test is uniform over all windows of a chosen readback. The
cutoff on a finite ratio list may depend on its prescribed radius.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B}
  {D L a R m q I b : ℕ} {A : ℝ}

theorem excluded_mono {Q : Finset ℂ} {E F : Finset (ℂ × ℂ)} {I J : ℕ}
    (he : E ⊆ F) (hi : I ≤ J) : excluded Q I E ⊆ excluded Q J F := by
  apply image_mono
  apply product_subset_product he
  intro w hw
  simp only [offsets,mem_product,mem_Icc] at hw ⊢
  omega

def permit (P : ℕ → Finset ℂ) (L a R m q I b : ℕ) (A : ℝ) : Keep :=
  fun k n w => k ≤ stage P n ∧ w ∉ excluded (P n) k (alerts P n) ∧
    Small P L a R m A q n w ∧
    w ∉ excluded (P n) I (bundle P L a I b A n)

def Ready (h : Boards P B) (L a q : ℕ) (A : ℝ) (R m : ℕ) :=
  ⋂ I, ⋃ b, retained h (permit P L a R m q I b A)

theorem permit_mono (k j : ℕ) (hk : k ≤ j) (n : ℕ) (w : Tail.Window) :
    permit P L a R m q I b A j n w → permit P L a R m q I b A k n w :=
  fun h => ⟨hk.trans h.1,fun h' => h.2.1 (excluded_mono (Subset.refl _) hk h'),h.2.2⟩

theorem list_mono {J : ℕ} (hi : I ≤ J) (k n : ℕ) (w : Tail.Window) :
    permit P L a R m q J b A k n w → permit P L a R m q I b A k n w :=
  fun h => ⟨h.1,h.2.1,h.2.2.1,fun h' => h.2.2.2 (excluded_mono (bundle_mono hi) hi h')⟩

theorem ratio_price (h : Boards P B) (hs : SlowLines P D) (ho : Angles.ObserverBounds P)
    (q L a I : ℕ) (hA : 8 ≤ A) :
    ∃ b, ∀ᶠ n in atTop, q * (excluded (P n) I (bundle P L a I b A n)).card ≤ (box (P n)).card := by
  obtain ⟨C,hC,hB⟩ := h.area
  obtain ⟨b,hb⟩ := bundle_sparse h hs ho (C*q*(offsets I).card) L a I hA
  refine ⟨b,?_⟩
  filter_upwards [hb] with n hn
  apply Nat.le_of_mul_le_mul_left _ hC
  apply le_trans _ (hn.trans (hB n))
  rw [←mul_assoc]
  unfold excluded
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  rw [card_product,mul_comm (bundle P L a I b A n).card,←mul_assoc]

theorem permit_price (h : Boards P B) (hs : SlowLines P D) (ho : Angles.ObserverBounds P)
    (q R L a : ℕ) (hA : 8 ≤ A) :
    ∃ m : ℕ, 0 < m ∧ ∀ I : ℕ, ∃ b : ℕ, ∀ k, ∀ᶠ n in atTop,
      R * #{w ∈ box (P n) | ¬permit P L a R m q I b A k n w} ≤ (box (P n)).card := by
  obtain ⟨m,hm,hu⟩ := small_bound h hs ho q (2*(2*R)) L a R hA
  refine ⟨m,hm,fun I => ?_⟩
  obtain ⟨b,hb⟩ := ratio_price h hs ho (2*(2*R)) L a I hA
  refine ⟨b,fun k => ?_⟩
  have ha := ((alert_rare h hs).large h) k (2*R)
  filter_upwards [ha,hu,hb,(stage_grows h hs).eventually (eventually_ge_atTop k)]
    with n ha hu hb hn
  let X := {w ∈ box (P n) | ¬skipPairs P (fun _ => alerts P) k n w}
  let Y := {w ∈ box (P n) | ¬Small P L a R m A q n w}
  let Z := excluded (P n) I (bundle P L a I b A n)
  have ht : {w ∈ box (P n) | ¬permit P L a R m q I b A k n w} ⊆ X ∪ (Y ∪ Z) := by
    intro w hw
    have hh := Finset.mem_filter.mp hw
    by_cases h₁ : w ∈ excluded (P n) k (alerts P n)
    · exact mem_union_left _ (mem_filter.mpr ⟨hh.1,fun h' => h' h₁⟩)
    by_cases h₂ : Small P L a R m A q n w
    · exact mem_union_right _ (mem_union_right _ (by_contra fun h' => hh.2 ⟨hn,h₁,h₂,h'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hh.1,h₂⟩))
  exact (Nat.mul_le_mul_left _ (card_le_card ht)).trans
    (Angles.Repeated.union_cost ha (Angles.Repeated.union_cost hu hb))

theorem ready_price (e : Weak h φ ν) (hs : SlowLines P D) (ho : Angles.ObserverBounds P)
    (q L a : ℕ) (hA : 8 ≤ A) (hR : 0 < R) :
    ∃ m : ℕ, 0 < m ∧ (ν : Measure (State B)).real (Ready h L a q A R m)ᶜ ≤ 1/R := by
  obtain ⟨m,hm,hu⟩ := permit_price h hs ho q R L a hA
  refine ⟨m,hm,?_⟩
  unfold Ready
  apply antitone_price _ (by positivity)
  · intro I
    obtain ⟨b,hb⟩ := hu I
    exact (measureReal_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion _ b))).trans
      (retained_price e hR permit_mono hb)
  intro I J hi
  exact Set.iUnion_mono fun _ => retained_mono (list_mono hi)

theorem ready_often (e : Weak h φ ν) (hs : SlowLines P D) (ho : Angles.ObserverBounds P)
    (q L a : ℕ) (hA : 8 ≤ A) :
    ∀ᵐ x ∂(ν : Measure (State B)), ∀ r : ℕ, ∃ R ≥ r, ∃ m : ℕ, 0 < m ∧
      x ∈ Ready h L a q A R m :=
  arbitrarily (Ready h L a q A) fun _ hR => ready_price e hs ho q L a hA hR

variable {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}

structure Trial (h : Boards P B) (x : State B)
    (L a R m q I b : ℕ) (A : ℝ)
    (p : ℕ → ℕ) (w : ℕ → Tail.Window) (z u : ℤ → ℝ) (g : ℕ → ℝ) : Prop
    extends Read h x p w z u g where
  budget : ∀ n, Small P L a R m A q (p n) (w n)
  clean : ∀ n, w n ∉ excluded (P (p n)) I (bundle P L a I b A (p n))

theorem trial_exists (hx : x ∈ Ready h L a q A R m)
    (hd : Deep x) (hv : Valid x.1) (hr : Regular x) (h₃ : (system B).Three x)
    (I : ℕ) :
    ∃ b p w z u g, Trial h x L a R m q I b A p w z u g := by
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx I)
  obtain ⟨p,w,hs,hp,hw⟩ := retained_read hd hv hb
  obtain ⟨i,j,_,hij,_⟩ := h₃.sorted
  obtain ⟨u,hu,hg,he⟩ := hs.recover hr h₃ hij
  exact ⟨b,p,w,_,u,_,⟨⟨hs,hu,hg,he⟩,hp,fun n => (hw n).2.1,fun n => (hw n).2.2.1⟩,
    fun n => (hw n).2.2.2.1,fun n => (hw n).2.2.2.2⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
