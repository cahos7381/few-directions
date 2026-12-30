module

public import Addenda.Limits.GaugeBudget

/-!
# Charging all labels to directions through a doubled point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Gauge

open scoped Classical
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {f : ι → ℂ}

theorem capacity.two (hm : capacity S x y M) (hd : d∈dirs S x y) : 2 ≤ M d := by
  obtain ⟨i,hi,j,hj,hne,he⟩ := mem_dirs.mp hd
  have ha : i∈row S x y d (height x y d j) :=
    row_mem.mpr ⟨hi,height_eq.mpr ((slope_eq hne).mp he)⟩
  have hb : j∈row S x y d (height x y d j) := row_mem.mpr ⟨hj,rfl⟩
  exact (one_lt_card.mpr ⟨i,ha,j,hb,ne_of_apply_ne x hne⟩).trans_le
    (hm _ hd _ ⟨i,ha,j,hb,hne⟩)

theorem Chart.choose (hc : Chart S x y) (hi : i∈S) :
    ∃ f : ι → ℂ, (∀ k∈S, f k∈dirs S x y) ∧
      ∀ k∈S, ∃ l∈S, x i ≠ x l ∧ along x y (f k) l i ∧ along x y (f k) k i := by
  have he : ∃ j∈S, x j ≠ x i := by
    by_contra! h
    exact hc.spans.one_var _ h
  obtain ⟨j,hj,h⟩ := he
  let f k := if x k=x i then slope x y j i else slope x y k i
  refine ⟨f,?_,?_⟩
  · intro k hk
    unfold f
    split
    · exact here hj hi h
    next hn => exact here hk hi hn
  intro k hk
  unfold f
  split
  next he =>
    exact ⟨j,hj,h.symm,along_slope h,by simp [along,he,hc.sep k hk i hi he]⟩
  next hn => exact ⟨k,hk,Ne.symm hn,along_slope hn,along_slope hn⟩

theorem Chart.double_charge (hc : Chart S x y) (hm : capacity S x y M)
    (hi : i∈S) (hj : j∈S) (hn : i ≠ j) (hx : x i=x j)
    (hf : ∀ k∈S, ∃ l∈S, x i ≠ x l ∧ along x y (f k) l i ∧ along x y (f k) k i)
    (hd : d∈dirs S x y) :
    ((S.erase i |>.erase j).filter (fun k => f k=d)).card + 2 ≤ M d := by
  let A := (S.erase i |>.erase j).filter (fun k => f k=d)
  change A.card + 2 ≤ M d
  rcases A.eq_empty_or_nonempty with h|⟨k,hk⟩
  · simpa [h] using hm.two hd
  have h₀ : A ⊆ S := (filter_subset _ _).trans
    ((erase_subset _ _).trans (erase_subset _ _))
  have he := (mem_filter.mp hk).2
  obtain ⟨l,hl,hne,ha,_⟩ := hf k (h₀ hk)
  rw [he] at ha
  let R := row S x y d (height x y d i)
  have h₁ : i∈R := row_mem.mpr ⟨hi,rfl⟩
  have h₂ : j∈R := row_mem.mpr ⟨hj,by simp [height,hx,hc.sep _ hi _ hj hx]⟩
  have h₃ : l∈R := row_mem.mpr ⟨hl,height_eq.mpr ha⟩
  have hs : A ⊆ R := by
    intro z hz
    obtain ⟨_,_,_,_,he'⟩ := hf z (h₀ hz)
    rw [(mem_filter.mp hz).2] at he'
    exact row_mem.mpr ⟨h₀ hz,height_eq.mpr he'⟩
  have he' : j∉A := fun he' => notMem_erase _ _ (mem_filter.mp he').1
  have hi' : i∉insert j A := by
    intro he'
    exact notMem_erase _ _ (mem_erase.mp (mem_filter.mp
      ((mem_insert.mp he').resolve_left hn)).1).2
  have hh := card_le_card (insert_subset h₁ (insert_subset h₂ hs))
  rw [card_insert_of_notMem hi',card_insert_of_notMem he'] at hh
  exact hh.trans (hm _ hd _ ⟨i,h₁,l,h₃,hne⟩)

theorem Chart.double (hc : Chart S x y) (hm : capacity S x y M)
    (hi : i∈S) (hj : j∈S) (hn : i ≠ j) (hx : x i=x j) :
    S.card + 2*(dirs S x y).card ≤ (∑ d∈dirs S x y, M d) + 2 := by
  obtain ⟨f,h,hf⟩ := hc.choose hi
  have he := sum_le_sum (fun _ hd => hc.double_charge hm hi hj hn hx hf hd)
  have hs : (S.erase i |>.erase j) ⊆ S :=
    (erase_subset _ _).trans (erase_subset _ _)
  have ht := card_eq_sum_card_fiberwise (s:=(S.erase i |>.erase j))
    (t:=dirs S x y) (f:=f) (fun _ hz => h _ (hs hz))
  rw [sum_add_distrib,← ht,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_erase.mpr ⟨hn.symm,hj⟩),card_erase_of_mem hi] at he
  omega

end Gauge

end Directions
