/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadic

/-!
# At most four torsion points under a strict dyadic expansion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {h : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

def Expands (v : Valuation ℂ Γ) (T : Finset ι) (X Y : ι → ℂ) : Prop :=
  ∀ i∈T, ∃ c : Γ, 0<c ∧ c<1 ∧ ∀ j∈T, v (X i-X j)=c*v (Y i-Y j)

namespace Expands

variable (e : Expands v T X Y)
include e

theorem smaller {i j : ι} (hi : i∈T) (hj : j∈T) (hn : Y i≠Y j) :
    v (X i-X j)<v (Y i-Y j) := by
  obtain ⟨c,_,hc,he⟩ := e i hi
  rw [he j hj]
  exact (mul_lt_mul_of_pos_right hc (pos_iff_ne_zero.mpr
    (by simpa using sub_ne_zero.mpr hn))).trans_eq (one_mul _)

theorem close (hy : ∀ j∈T, v (Y j)=1) {i j : ι} (hi : i∈T) (hj : j∈T) :
    v (X i-X j)<1 := by
  obtain ⟨c,_,hc,he⟩ := e i hi
  rw [he j hj]
  have hs := v.map_sub_le (hy i hi).le (hy j hj).le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs zero_le) (by rwa [mul_one])

theorem turn {u w : ℂ} (hu : v u=1) (hw : v w=1) :
    Expands v T (fun i => u*X i) (fun i => w*Y i) := by
  intro i hi
  obtain ⟨c,hc,hc',he⟩ := e i hi
  refine ⟨c,hc,hc',?_⟩
  intro j hj
  rw [←mul_sub,←mul_sub,map_mul,map_mul,hu,hw,one_mul,one_mul]
  exact he j hj

variable (hv : v 2<1) (hh : 0<h)
    (hx : ∀ i∈T, X i∈roots h) (hy : ∀ i∈T, Y i∈roots h)
    (hi : Set.InjOn X ↑T) (hj : Set.InjOn Y ↑T)

include hv hh hx hy hi hj

theorem near_level {i j k : ι} (ha : i∈T) (hb : j∈T) (hc : k∈T)
    (hij : i≠j) (hik : i≠k) (hn : v (Y i-Y k)<1) :
    v (X i-X k)≤v (X i-X j) := by
  by_contra! hl
  have hs := e.smaller ha hb (fun h => hij (hj ha hb h))
  have ht := e.smaller ha hc (fun h => hik (hj ha hc h))
  have hu := step hv hh (hx i ha) (hx j hb) (hy i ha) (hy j hb)
    (fun h => hij (hi ha hb h)) hs (v.map_sub_le (valroot v hh (hy _ ha)).le
      (valroot v hh (hy _ hb)).le)
  have hw := step hv hh (hx i ha) (hx j hb) (hx i ha) (hx k hc)
    (fun h => hij (hi ha hb h)) hl (ht.trans hn).le
  obtain ⟨c,hp,_,he⟩ := e i ha
  rw [he _ hb,he _ hc,sq] at hw
  rw [he _ hb,sq] at hu
  have he' := le_of_mul_le_mul_right hu (pos_iff_ne_zero.mpr
    (by simpa using sub_ne_zero.mpr (fun h => hij (hj ha hb h) : Y i≠Y j)))
  have hf := mul_le_mul_of_nonneg_left he' (show 0≤c from zero_le)
  have hg := mul_lt_mul_of_pos_left hn hp
  rw [mul_one] at hg
  have hh := pow_lt_pow_left₀ hg zero_le (by decide : (2:ℕ)≠0)
  rw [sq,sq] at hh
  exact hh.not_ge (hf.trans hw)

theorem dyadic_four : T.card≤4 := by
  have hu (i) (hi : i∈T) := valroot v hh (hy i hi)
  have near (i) (_hai : i∈T) : (T.filter fun j => v (Y i-Y j)<1).card≤2 := by
    by_contra! he
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp he
    have h (j k) (hj : j ∈ T.filter fun r => v (Y i-Y r)<1)
        (hk : k ∈ T.filter fun r => v (Y i-Y r)<1) : v (Y j-Y k)<1 := by
      rw [show Y j-Y k=(Y i-Y k)-(Y i-Y j) by ring]
      exact v.map_sub_lt (mem_filter.mp hk).2 (mem_filter.mp hj).2
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    have hc' := (mem_filter.mp hc).1
    have h₁ := (e.near_level hv hh hx hy hi hj hb' hc' ha' hbc hab.symm (h _ _ hb ha)).antisymm
      (e.near_level hv hh hx hy hi hj hb' ha' hc' hab.symm hbc (h _ _ hb hc))
    have h₂ := (e.near_level hv hh hx hy hi hj hc' hb' ha' hbc.symm hac.symm (h _ _ hc ha)).antisymm
      (e.near_level hv hh hx hy hi hj hc' ha' hb' hac.symm hbc.symm (h _ _ hc hb))
    rw [v.map_sub_swap (X b) (X a)] at h₁
    rw [v.map_sub_swap (X c) (X a),v.map_sub_swap (X c) (X b)] at h₂
    exact no_equilateral hv hh (hx a ha') (hx b hb') (hx c hc')
      (fun e => hab (hi ha' hb' e)) (fun e => hbc (hi hb' hc' e)) (fun e => hac (hi ha' hc' e))
      h₁ h₂ (e.close hu hb' hc')
  by_contra! ht
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<T.card by omega)
  have hl := near a ha
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.filter fun j => v (Y a-Y j)<1).card<T.card by omega)
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card (show
    ((T.filter fun j => v (Y a-Y j)<1) ∪ (T.filter fun j => v (Y b-Y j)<1)).card<T.card by
      have h₀ := near b hb
      exact (card_union_le ..).trans_lt (by omega))
  have far {i j : ι} (hi : i∈T) (hj : j∈T) (hn : j∉T.filter fun k => v (Y i-Y k)<1) :
      i≠j ∧ v (Y i-Y j)=1 := by
    have ht : ¬v (Y i-Y j)<1 := fun h => hn (mem_filter.mpr ⟨hj,h⟩)
    exact ⟨fun h => ht (by simp [h]),(v.map_sub_le (hu i hi).le (hu j hj).le).antisymm
      (not_lt.mp ht)⟩
  obtain ⟨hab,eab⟩ := far ha hb hb'
  obtain ⟨hac,eac⟩ := far ha hc (fun h => hc' (mem_union_left _ h))
  obtain ⟨hbc,ebc⟩ := far hb hc (fun h => hc' (mem_union_right _ h))
  obtain ⟨_,_,_,e₁⟩ := e a ha
  obtain ⟨_,_,_,e₂⟩ := e b hb
  have h₁ : v (X a-X b)=v (X b-X c) := by
    rw [v.map_sub_swap (X a) (X b),e₂ _ ha,e₂ _ hc,v.map_sub_swap (Y b) (Y a),eab,ebc]
  have h₂ : v (X a-X c)=v (X a-X b) := by rw [e₁ _ hc,e₁ _ hb,eac,eab]
  exact no_equilateral hv hh (hx a ha) (hx b hb) (hx c hc)
    (fun e => hab (hi ha hb e)) (fun e => hbc (hi hb hc e)) (fun e => hac (hi ha hc e))
    h₁ (h₂.trans h₁) (e.close hu hb hc)

end Expands
end Residue
end HalfFan

end Directions.BandGap.Lift

