module

public import Directions.NearMinimum.SweepScale

/-!
# Conic traces on arbitrary samples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {p z : ℂ}

/-- A full trace, containing at least five points in general position. -/
structure Complete (O A : Finset ℂ) : Prop where
  sub : A ⊆ O
  many : 5 ≤ A.card
  general : General A
  curve : OnConic A
  full : ∀ x ∈ O, OnConic (insert x A) → x ∈ A

def rich (O : Finset ℂ) (k : ℕ) : Finset (Finset ℂ) :=
  O.powerset.filter fun A => k ≤ A.card ∧ Complete O A

theorem mem_rich : A ∈ rich O k ↔ k ≤ A.card ∧ Complete O A := by
  simp only [rich,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨h.2.sub,h⟩⟩

namespace Complete

theorem witness (a : Complete O A) :
    ∃ q : Coeff, q ≠ 0 ∧ locus O q = A := by
  obtain ⟨q,hq,ht⟩ := on_conic.mp a.curve
  refine ⟨q,hq,Subset.antisymm ?_ (fun x hx => mem_filter.mpr ⟨a.sub hx,ht _ hx⟩)⟩
  intro x hx
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  apply a.full x hx
  refine on_conic.mpr ⟨q,hq,?_⟩
  intro z h
  rcases mem_insert.mp h with rfl|h
  · exact hz
  exact ht _ h

theorem inside (a : Complete O A) (ho : X ⊆ O) (hc : OnConic X)
    (hi : 5 ≤ (A ∩ X).card) : X ⊆ A := by
  obtain ⟨q,hq,ht⟩ := on_conic.mp a.curve
  intro z hz
  apply a.full z (ho hz)
  have hv : eval z q = 0 := by
    by_contra hn
    obtain ⟨p,hp,hu⟩ := on_conic.mp hc
    have h := limit (p := z) a.general ht (inter_subset_left (s₁ := A) (s₂ := X))
      (on_conic.mpr ⟨p,hp,fun x hx => hu _ (insert_subset hz inter_subset_right hx)⟩) hn
    omega
  refine on_conic.mpr ⟨q,hq,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact hv
  exact ht _ hx

theorem pair (a : Complete O A) (b : Complete O B) (hne : A ≠ B) :
    (A ∩ B).card ≤ 4 := by
  by_contra! h
  have h' : 5 ≤ (A ∩ B).card := by omega
  exact hne (Subset.antisymm (b.inside a.sub a.curve (by rwa [inter_comm]))
    (a.inside b.sub b.curve h'))

theorem unique (a : Complete O A) (b : Complete O B) (hx : 5 ≤ X.card)
    (ha : X ⊆ A) (hb : X ⊆ B) : A = B := by
  by_contra hn
  exact (by decide : ¬5 ≤ 4) (hx.trans ((card_le_card (subset_inter ha hb)).trans (a.pair b hn)))

end Complete


theorem incidence (he : ∀ A ∈ E, Complete O A) :
    ((∑ A ∈ E, A.card)-1280*(O.card+E.card))^9 ≤ 8192^9*O.card^5*E.card^8 := by
  choose! q hq ht using fun A h => (he A h).witness
  have ho : Sweep.Ordinary E O q := by
    refine ⟨hq,?_⟩
    intro A ha B hb hn
    rw [ht _ ha,ht _ hb]
    exact (he A ha).pair (he B hb) hn
  have h := ho.incidence
  rwa [sum_congr rfl (show ∀ A ∈ E, (locus O (q A)).card = A.card from
    fun A ha => congrArg card (ht _ ha))] at h

theorem total (he : ∀ A ∈ E, Complete O A) : E.card ≤ O.card.choose 5 := by
  choose! f hf hg using fun A h => exists_subset_card_eq (he A h).many
  rw [←card_powersetCard]
  apply card_le_card_of_injOn f
  · exact fun A ha => mem_powersetCard.mpr ⟨(hf A ha).trans (he A ha).sub,hg A ha⟩
  intro A ha B hb h
  exact (he A ha).unique (he B hb) (hg A ha).ge (hf A ha) (by rw [h];exact hf _ hb)

theorem many (h : ∀ A ∈ E, Complete O A) (hk : ∀ A ∈ E, k ≤ A.card) :
    k*E.card ≤ 5120*O.card ∨ k^9*E.card ≤ 32768^9*O.card^5 := by
  by_cases hs : k ≤ 5120
  · right
    have hc : O.card.choose 5 ≤ O.card^5 := (Nat.choose_le_pow _ _)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ((total h).trans hc)
  by_cases hn : k*E.card ≤ 5120*O.card
  · exact Or.inl hn
  right
  have hp : 0 < E.card := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hn
  have hl : k*E.card ≤ ∑ A ∈ E, A.card := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum hk
  have hu := Nat.mul_le_mul_right E.card (le_of_not_ge hs)
  have hv : k*E.card ≤ 4*((∑ A ∈ E, A.card)-1280*(O.card+E.card)) := by
    linarith only [hl,hu,hn,Nat.sub_add_cancel
      (by linarith only [hu,hl,hn] : 1280*(O.card+E.card) ≤ ∑ A ∈ E, A.card)]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < E.card^8)
  calc
    _ = (k*E.card)^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hv _
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (incidence h)
    _ = _ := by ring

theorem rich_bound (O : Finset ℂ) (k : ℕ) :
    k*(rich O k).card ≤ 5120*O.card ∨
    k^9*(rich O k).card ≤ 32768^9*O.card^5 :=
  many (fun _ h => (mem_rich.mp h).2) (fun _ h => (mem_rich.mp h).1)

end Trace

end Directions
