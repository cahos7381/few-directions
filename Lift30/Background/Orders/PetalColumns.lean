module

public import Directions.Conic.JamisonLayers

/-!
# Selecting complete pairs of columns and at most one singleton
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


def fixed (S : Finset ℂ) (p : ℂ) := S.filter fun z => z^2=p

theorem fixed_roots (hh : 0<h) (hp : IsPrimitiveRoot p h) :
    (fixed (roots h) p).card≤h%2 := by
  rcases Nat.even_or_odd h with h₁|h₁
  · rw [Nat.even_iff.mp h₁,nonpos_iff_eq_zero,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨l,hl⟩ := h₁
    apply hp.pow_ne_one_of_pos_of_lt (show l≠0 by omega) (by omega)
    rw [←he,←pow_mul,show 2*l=h by omega]
    exact (mem_roots hh).mp hz
  rw [Nat.odd_iff.mp h₁,card_le_one_iff]
  intro x y hx hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx'.trans hy'.symm) with e|e
  · exact e
  have he := (mem_roots hh).mp hx
  rw [e,h₁.neg_pow,(mem_roots hh).mp hy] at he
  norm_num at he

def Closed (S : Finset ℂ) (p : ℂ) := ∀ x∈S, p/x∈S

theorem closed_roots (hh : 0<h) (hp : p∈roots h) : Closed (roots h) p := by
  intro z hz
  rw [div_eq_mul_inv]
  exact mul_mem_roots hh hp (inv_mem_roots hh hz)

theorem pair_columns (hh : 0<h) (hp : IsPrimitiveRoot p h) (hj : 2*j≤h) :
    ∃ S⊆roots h, Closed S p ∧ S.card=2*j ∧ (fixed S p).card=0 := by
  have hq := (mem_roots hh).mpr hp.pow_eq_one
  have hu := unit_ne (roots_unit hh hq)
  induction j with
  | zero => exact ⟨∅,empty_subset _,by simp [Closed],by simp,by simp [fixed]⟩
  | succ j ih =>
    obtain ⟨S,hs,hc,he,hf⟩ := ih (by omega)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬roots h⊆S∪fixed (roots h) p from by
      intro hi
      have hl := (card_le_card hi).trans (card_union_le ..)
      rw [card_roots hh] at hl
      have := fixed_roots hh hp
      omega)
    rw [mem_union,not_or] at hx'
    have hv := closed_roots hh hq x hx
    have hn := unit_ne (roots_unit hh hx)
    have hr : x^2≠p := fun ha => hx'.2 (mem_filter.mpr ⟨hx,ha⟩)
    have hb : x≠p/x := fun e => hr (by rw [pow_two,←eq_div_iff hn];exact e)
    have hl : p/x∉S := fun ht => hx'.1 (by simpa [div_div_cancel₀ hu] using hc _ ht)
    refine ⟨insert x (insert (p/x) S),insert_subset hx (insert_subset hv hs),?_,?_,?_⟩
    · intro z hz
      simp only [mem_insert] at hz ⊢
      rcases hz with rfl|rfl|hz
      · exact .inr (.inl rfl)
      · exact .inl (div_div_cancel₀ hu)
      exact .inr (.inr (hc _ hz))
    · rw [card_insert_of_notMem (by simp [hb,hx'.1]),card_insert_of_notMem hl];omega
    rw [card_eq_zero] at hf ⊢
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hm⟩ := mem_filter.mp hz
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · exact hr hm
    · apply hb
      have hw := (eq_div_iff (unit_ne (roots_unit hh hv))).mpr ((pow_two _).symm.trans hm)
      rw [div_div_cancel₀ hu] at hw
      exact hw.symm
    exact notMem_empty _ (hf.subset (mem_filter.mpr ⟨hz,hm⟩))

theorem columns (hh : 0<h) (hp : IsPrimitiveRoot p h) (hn : n≤k*h) (hj : n≤k*(2*j)) :
    ∃ S⊆roots h, Closed S p ∧ n≤k*S.card ∧ S.card+(fixed S p).card≤2*j := by
  by_cases he : 2*j≤h
  · obtain ⟨S,hs,hc,ht,hf⟩ := pair_columns hh hp he
    exact ⟨S,hs,hc,ht ▸ hj,by omega⟩
  have := fixed_roots hh hp
  exact ⟨roots h,Subset.refl _,closed_roots hh ((mem_roots hh).mpr hp.pow_eq_one),
    by rwa [card_roots hh],by rw [card_roots hh];omega⟩

def strip (g : ℂ) (k : ℕ) (S : Finset ℂ) :=
  (range k ×ˢ S).image fun w => g^w.1*w.2

theorem mem_strip : u∈strip g k S ↔ ∃ i<k, ∃ v∈S, g^i*v=u := by
  simp [strip,and_assoc,exists_and_left]

theorem strip_sub (hs : S⊆roots h) : strip g k S⊆layers g h k := by
  intro z hz
  obtain ⟨i,hi,v,hv,rfl⟩ := mem_strip.mp hz
  exact mem_layers.mpr ⟨_,hi,_,hs hv,rfl⟩

theorem strip_card (hh : 0<h) (hg : g≠0) (hd : Distinct (g^h) (2*k)) (hs : S⊆roots h) :
    (strip g k S).card=k*S.card := by
  rw [strip,card_image_of_injOn,card_product,card_range]
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
  obtain ⟨hi,hx⟩ := mem_product.mp hx
  obtain ⟨hj,hy⟩ := mem_product.mp hy
  have ht : k≤2*k := by omega
  obtain ⟨rfl,rfl⟩ := coord_inj hg hd hh ((mem_range.mp hi).trans_le ht)
    ((mem_range.mp hj).trans_le ht) (hs hx) (hs hy) he
  rfl

end Turn.Petals

end Directions
