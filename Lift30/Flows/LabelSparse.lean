/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LabelEdges

/-!
# Retaining heavy labels while discarding few matchings
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
    {u τ : ℤ → ℝ} {S : Scene R w u τ J} {t i l : ℤ} {k b q : ℕ} {ρ : ℝ}

namespace Scene

def Full (S : Scene R w u τ J) := ∀ t, R.activity w t = 1 → ∃ j, S.tag j = t

def selected (S : Scene R w u τ J) (A : Finset ℤ) : Finset J :=
  (A.finite_toSet.preimage S.inj.injOn).toFinset

theorem mem_selected (S : Scene R w u τ J) (A : Finset ℤ) (j : J) :
    j ∈ S.selected A ↔ S.tag j ∈ A := by
  simp [selected]

theorem selected_le (S : Scene R w u τ J) (A : Finset ℤ) :
    (S.selected A).card ≤ A.card :=
  card_le_card_of_injOn S.tag (fun j hj => (S.mem_selected A j).mp hj) S.inj.injOn

theorem Full.selected_eq (h : S.Full) {A : Finset ℤ}
    (ha : ∀ t ∈ A, R.activity w t = 1) : (S.selected A).card = A.card := by
  apply le_antisymm (S.selected_le A)
  apply le_trans _ (card_image_le (f := S.tag))
  apply card_le_card
  intro t ht
  obtain ⟨j,rfl⟩ := h t (ha t ht)
  exact mem_image.mpr ⟨j,(S.mem_selected _ _).mpr ht,rfl⟩

theorem sec_eq (S : Scene R w u τ J) (hb : Base R w) {j : J} (he : swap w (S.tag j) i l) :
    secTime (R.velocity w) u i l = τ (S.tag j) := by
  apply (div_eq_iff (sub_ne_zero.mpr (hb.speeds.ne ((flow K).swap_ne he)))).mpr
  exact S.secant j i l he

theorem finite (S : Scene R w u τ J) (ht : Row.Trend τ 1) (W : Set J) (r : ℝ) :
    (labelWindow (τ ∘ S.tag) W r).Finite := by
  obtain ⟨m,hm,hg⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).and
    (Row.Trend.guard ht)).exists
  apply (S.selected (Tail.axis (2*m))).finite_toSet.subset
  intro j hj
  exact (S.mem_selected _ _).mpr (hg _ (hj.2.trans hm))

end Scene

def Rare (R : Readout K) (w : World K) (k q : ℕ) :=
  ∀ᶠ m : ℕ in atTop, q*(badSet (late (heavy R) k) w m).card < m

theorem Rare.mono (h : Rare R w k q) (hkb : k ≤ b) : Rare R w b q := by
  filter_upwards [h] with m hm
  apply lt_of_le_of_lt _ hm
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨ht,hh,he⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,fun hw => hh (heavy_mono hkb hw),he⟩

theorem Generous.choose (h : Generous R w) (hb : Base R w) (S : Scene R w u τ J) (q : ℕ) :
    ∃ k, Rare R w k q ∧ ∃ t, heavy R k w t := by
  obtain ⟨k,hk⟩ := h.sparse q
  obtain ⟨j,_⟩ := S.complete 0 1 zero_ne_one
  obtain ⟨l,hl⟩ := h.active_heavy hb (S.live j)
  exact ⟨max k l,Rare.mono hk (le_max_left ..),_,heavy_mono (le_max_right ..) hl⟩

theorem Rare.sparse (h : Rare R w k q) (hg : Generous R w) (hb : Base R w)
    (S : Scene R w u τ J) (ht : Row.Trend τ 1) (hρ : 0 < ρ) (hq : 64/ρ < q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, M < r → ∃ L : Finset J, 16*(L.card:ℝ) < ρ*r ∧
      ∀ i l, i ≠ l → |secTime (R.velocity w) u i l| < r →
        (∃ j ∈ large S k, swap w (S.tag j) i l) ∨ ∃ j ∈ L, swap w (S.tag j) i l := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Row.Trend.guard ht).and h)
  refine ⟨max 1 N,by positivity,?_⟩
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  let m := ⌈r⌉₊
  have hm : r ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ r)
  have hn : N ≤ m := by exact_mod_cast (hr₂.trans_le hm).le
  let A := badSet (late (heavy R) k) w (2*m)
  refine ⟨S.selected A,?_,?_⟩
  · have hh : q*(S.selected A).card < 2*m :=
      (Nat.mul_le_mul_left q (S.selected_le _)).trans_lt (hN (2*m) (by omega)).2
    have hh' : (q:ℝ)*(S.selected A).card < 2*m := by exact_mod_cast hh
    have hq' := (div_lt_iff₀ hρ).mp hq
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (q:ℝ))
    have hp : 64*r < (q:ℝ)*ρ*r := mul_lt_mul_of_pos_right hq' (by linarith)
    linarith only [hh',hp,hm',hr₁]
  intro i l hi he
  obtain ⟨j,hj⟩ := S.complete i l hi
  by_cases hw : heavy R k w (S.tag j)
  · exact .inl ⟨j,hw,hj⟩
  right
  refine ⟨j,(S.mem_selected _ _).mpr (mem_filter.mpr ⟨?_,hw,hg.active_heavy hb (S.live j)⟩),hj⟩
  rw [S.sec_eq hb hj] at he
  exact (hN m hn).1 _ (he.le.trans hm)

end Lift30.Second

