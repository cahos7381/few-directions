/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowSizes
public import Directions.Occupancy.Coordinates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

/-! A finite determinant table suffices for a set obtained from S and its negative dilation. -/

def Seen (D : List ℂ) (x : ℂ) := ∃ y ∈ (1:ℂ)::D, det x y = 0

def entry (D : List ℂ) (i : ℕ) : ℂ := ((1:ℂ)::D)[i]?.getD 1

def Triple (D : List ℂ) (t : ℝ) (x y : ℂ) :=
  Seen D (x-y) ∧ Seen D (x+t • y) ∧ Seen D (y+t • x)

def Against (D : List ℂ) (t : ℝ) (x : ℂ) (S : Finset ℂ) := ∀ y ∈ S, Triple D t x y

structure Test (D : List ℂ) (t : ℝ) (S : Finset ℂ) : Prop where
  singles : ∀ x ∈ S, Seen D x
  pairs : ∀ x ∈ S, ∀ y ∈ S, Triple D t x y

variable {D : List ℂ} {t : ℝ} {x y z : ℂ} {S : Finset ℂ}

theorem hit (i : ℕ) (h : det x (entry D i) = 0) : Seen D x := by
  refine ⟨entry D i,?_,h⟩
  unfold entry
  cases he : ((1:ℂ)::D)[i]? with
  | none => exact List.mem_cons_self
  | some y => exact List.mem_of_getElem? he

theorem hits (i j k : ℕ) (h₁ : det (x-y) (entry D i) = 0)
    (h₂ : det (x+t • y) (entry D j) = 0) (h₃ : det (y+t • x) (entry D k) = 0) :
    Triple D t x y := ⟨hit _ h₁,hit _ h₂,hit _ h₃⟩

theorem Triple.symm (h : Triple D t x y) : Triple D t y x := by
  obtain ⟨⟨z,hz,he⟩,h₁,h₂⟩ := h
  refine ⟨⟨z,hz,?_⟩,h₂,h₁⟩
  simp only [det,sub_re,sub_im] at he ⊢
  linear_combination -he

theorem Seen.self (h : Seen D x) (t : ℝ) : Triple D t x x := by
  obtain ⟨z,hz,he⟩ := h
  have hs : Seen D (x+t • x) := by
    refine ⟨z,hz,?_⟩
    simp only [det,add_re,add_im,smul_re,smul_im,smul_eq_mul] at he ⊢
    linear_combination (1+t)*he
  exact ⟨⟨z,hz,by simp [det]⟩,hs,hs⟩

theorem last_hit (h : Triple D t x y) : Against D t x {y} := by
  intro z hz
  rwa [mem_singleton.mp hz]

theorem more_hits (h : Triple D t x y) (hs : Against D t x S) :
    Against D t x (insert y S) := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact h
  exact hs z hz

theorem done_test (h : Seen D x) : Test D t {x} := by
  constructor
  · intro y hy; rwa [mem_singleton.mp hy]
  intro y hy z hz
  rw [mem_singleton.mp hy,mem_singleton.mp hz]
  exact h.self _

theorem add_test (h : Seen D x) (ha : Against D t x S) (hs : Test D t S) :
    Test D t (insert x S) := by
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact h
    exact hs.singles y hy
  intro y hy₀ z hz₀
  rcases mem_insert.mp hy₀ with rfl|hy <;> rcases mem_insert.mp hz₀ with rfl|hz
  · exact h.self _
  · exact ha _ hz
  · exact (ha _ hy).symm
  exact hs.pairs y hy z hz

theorem Seen.code_in (h : Seen D x) (hn : x ≠ 0) (hD : 0 ∉ (1:ℂ)::D) :
    code x ∈ ((1:ℂ)::D).toFinset.image code := by
  obtain ⟨y,hy,he⟩ := h
  have hn' : y ≠ 0 := fun e => hD (e ▸ hy)
  exact mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,((code_eq_iff_det hn hn').mpr he).symm⟩

theorem Test.cover (H : Test D t S) (ht : 0 < t) (hD : 0 ∉ (1:ℂ)::D) :
    codes (arms t S) ⊆ ((1:ℂ)::D).toFinset.image code := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  have hn := sub_ne_zero.mpr hne
  have ht' := neg_ne_zero.mpr ht.ne'
  rcases mem_arms.mp hx with rfl|hx|⟨u,hu,rfl⟩ <;>
    rcases mem_arms.mp hy with rfl|hy|⟨v,hv,rfl⟩
  · contradiction
  · rw [zero_sub,code_neg]
    exact (H.singles _ hy).code_in hne.symm hD
  · rw [zero_sub,code_neg,code_smul _ ht']
    exact (H.singles _ hv).code_in (fun h => hne (by rw [h,smul_zero])) hD
  · rw [sub_zero]
    exact (H.singles _ hx).code_in hne hD
  · exact (H.pairs _ hx _ hy).1.code_in hn hD
  · rw [neg_smul,sub_neg_eq_add] at hn ⊢
    exact (H.pairs _ hx _ hv).2.1.code_in hn hD
  · rw [sub_zero,code_smul _ ht']
    exact (H.singles _ hu).code_in (fun h => hne (by rw [h,smul_zero])) hD
  · have hh := sub_ne_zero.mpr hne.symm
    rw [code_sub_swap,neg_smul,sub_neg_eq_add]
    rw [neg_smul,sub_neg_eq_add] at hh
    exact (H.pairs _ hu _ hy).2.2.code_in hh hD
  rw [←smul_sub,code_smul _ ht']
  exact (H.pairs _ hu _ hv).1.code_in (sub_ne_zero.mpr (fun he => hne (by rw [he]))) hD

theorem Test.critical (H : Test D t S) (ht : 0 < t) (hS : NoOpp S)
    (hx : 1 ∈ S) (hy : -I ∈ S) (hD : 0 ∉ (1:ℂ)::D)
    (hl : D.length+1 ≤ 2*S.card) : Critical (arms t S) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have hz : 0 ∈ arms t S := mem_insert_self ..
    have hu : 1 ∈ arms t S := mem_arms.mpr (Or.inr (Or.inl hx))
    have hv : -I ∈ arms t S := mem_arms.mpr (Or.inr (Or.inl hy))
    have hh := (collinear_iff_turn (Ne.symm one_ne_zero) (Ne.symm (neg_ne_zero.mpr I_ne_zero))).mp
      (h.subset (Set.insert_subset hz (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))))
    simp [turn,det] at hh
  · exact ⟨S.card,hS.card ht⟩
  rw [card_lines,hS.card ht,Nat.add_sub_cancel]
  exact (card_le_card (H.cover ht hD)).trans
    (card_image_le.trans ((List.toFinset_card_le _).trans hl))

end ShortAsym

end Directions.Critical
