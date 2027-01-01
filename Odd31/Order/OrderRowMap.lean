/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderHead

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

namespace Rows

open Complex

variable {r m n i j : ℕ} {x y z : ℂ} {u : ℝ} {f : ℝ → ℝ}

theorem middle (hx : x ∈ rowModel r m n) (he : x.im=0) : Middle (halves m n) x.re := by
  rcases model_cases hx with ⟨a,ha,rfl⟩|h|h
  · simpa using ha
  · exact (he.not_gt (positive_row _ _ h)).elim
  have hp := positive_row _ _ h
  simp [he] at hp

theorem top (hx : x ∈ rowModel r m n) (he : x.im=1) : ∃ l : ℕ, l<r ∧ x=spoke l := by
  rcases model_cases hx with ⟨a,_,rfl⟩|h|h
  · simp at he
  · obtain ⟨l,hl,hh⟩ := mem_image.mp h
    exact ⟨l,mem_range.mp hl,hh.symm⟩
  have hp := positive_row _ _ h
  norm_num [he] at hp

theorem bottom (hx : x ∈ rowModel r m n) (he : x.im= -1) :
    ∃ l : ℕ, l<r ∧ x= -spoke (l:ℝ) := by
  obtain ⟨l,hl,hh⟩ := top (neg_doubled hx) (by simp [he])
  exact ⟨l,hl,neg_eq_iff_eq_neg.mp hh⟩

theorem admits (r m n : ℕ) (hu : Middle (halves m n) u) :
    u • (1:ℂ) ∈ rowModel r m n := by
  rcases hu with rfl|h|h
  · rw [zero_smul]
    exact origin_model ..
  · exact arm_mem _ h
  have he := neg_doubled (arm_mem (row r) h)
  rwa [neg_smul,neg_neg] at he

def act (f : ℝ → ℝ) (x : ℂ) : ℂ := if x.im=0 then f x.re • (1:ℂ) else x

theorem act_im (f : ℝ → ℝ) (x : ℂ) : (act f x).im = x.im := by
  unfold act
  split
  · next h => simp [h]
  rfl

theorem act_axis (f : ℝ → ℝ) (hx : x.im=0) : (act f x).re = f x.re := by
  simp [act,hx]

theorem act_else (f : ℝ → ℝ) (hx : x.im≠0) : act f x = x := ite_eq_right hx

theorem act_mem (hf : Warp (halves m n) (halves i j) f) (hx : x ∈ rowModel r m n) :
    act f x ∈ rowModel r i j := by
  unfold act
  split
  · next h => exact admits _ _ _ (hf.map_middle (middle hx h))
  next hn =>
    rcases row_y hx with h|h|h
    · contradiction
    · obtain ⟨l,hl,rfl⟩ := top hx h
      exact FamilyKey.rows_member i j hl
    obtain ⟨l,hl,rfl⟩ := bottom hx h
    exact neg_doubled (FamilyKey.rows_member i j hl)

theorem act_inj (r : ℕ) (hf : Warp (halves m n) (halves i j) f) :
    Set.InjOn (act f) (↑(rowModel r m n) : Set ℂ) := by
  intro x hx y hy h
  have he : x.im=y.im := by rw [←act_im f x,h,act_im]
  by_cases hn : x.im=0
  · have hm := he.symm.trans hn
    have hu := congrArg Complex.re h
    rw [act_axis f hn,act_axis f hm] at hu
    exact Complex.ext ((hf.equal (middle hx hn) (middle hy hm)).mp hu) he
  have hm : y.im≠0 := he ▸ hn
  rwa [act_else f hn,act_else f hm] at h

def Agrees (f : ℝ → ℝ) (x y z : ℂ) : Prop :=
  signReal (turn x y z) = signReal (turn (act f x) (act f y) (act f z))

theorem cycle (x y z : ℂ) : turn x y z = turn y z x := by
  simp only [turn,det,sub_re,sub_im]
  ring

theorem exchange (x y z : ℂ) : turn x y z = (-1) * turn x z y := by
  rw [turn,turn,det_swap,neg_one_mul]

theorem Agrees.cyc (h : Agrees f x y z) : Agrees f y z x := by
  rw [Agrees,←cycle x,←cycle (act f x)]
  exact h

theorem Agrees.flip (h : Agrees f x y z) : Agrees f x z y := by
  rw [Agrees,exchange x z y,exchange (act f x) (act f z) (act f y),sign_mul,sign_mul]
  exact congrArg (signReal (-1) * ·) h

theorem same_level (hf : Warp (halves m n) (halves i j) f)
    (hx : x ∈ rowModel r m n) (hy : y ∈ rowModel r m n) (he : x.im=y.im) (z : ℂ) :
    Agrees f x y z := by
  have ht : signReal (y.re-x.re) = signReal ((act f y).re-(act f x).re) := by
    by_cases hn : x.im=0
    · have hm := he.symm.trans hn
      rw [act_axis f hn,act_axis f hm]
      exact hf.sign (middle hy hm) (middle hx hn)
    rw [act_else f hn,act_else f (show y.im≠0 by rwa [←he])]
  simp only [Agrees,turn,det,sub_re,sub_im,act_im,←he,sub_self,zero_mul,sub_zero,
    System.sign_mul,ht]

theorem three_levels (hf : Warp (halves m n) (halves i j) f)
    (he : head r (halves m n) = head r (halves i j))
    (hx : x ∈ rowModel r m n) (hy : y ∈ rowModel r m n) (hz : z ∈ rowModel r m n)
    (ha : x.im=0) (hb : y.im=1) (hc : z.im= -1) : Agrees f x y z := by
  have ht (a b c : ℂ) (hu : a.im=0) (hv : b.im=1) (hw : c.im= -1) :
      turn a b c = 2*a.re-(b.re+c.re) := by
    simp only [turn,det,sub_re,sub_im,hu,hv,hw]
    ring
  rw [Agrees,ht x y z ha hb hc,ht _ _ _ ((act_im f x).trans ha)
    ((act_im f y).trans hb) ((act_im f z).trans hc),act_axis f ha,
      act_else f (by rw [hb];norm_num : y.im≠0),act_else f (by rw [hc];norm_num : z.im≠0)]
  obtain ⟨a,ha',rfl⟩ := top hy hb
  obtain ⟨b,hb',rfl⟩ := bottom hz hc
  apply compare hf he (middle hx ha)
  · simp only [spoke,neg_re]
    have ht : (b:ℝ) < r := by exact_mod_cast hb'
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  simp only [spoke,neg_re]
  have ht : (a:ℝ) < r := by exact_mod_cast ha'
  linarith [Nat.cast_nonneg (α:=ℝ) b]

theorem all_turns (hf : Warp (halves m n) (halves i j) f)
    (he : head r (halves m n) = head r (halves i j))
    (hx : x ∈ rowModel r m n) (hy : y ∈ rowModel r m n) (hz : z ∈ rowModel r m n) :
    Agrees f x y z := by
  by_cases hxy : x.im=y.im
  · exact same_level hf hx hy hxy z
  by_cases hyz : y.im=z.im
  · exact (same_level hf hy hz hyz x).cyc.cyc
  by_cases hxz : x.im=z.im
  · exact (same_level hf hx hz hxz y).flip
  have center {a b c : ℂ} (ha : a ∈ rowModel r m n) (hb : b ∈ rowModel r m n)
      (hc : c ∈ rowModel r m n) (ha' : a.im=0) (hab : a.im≠b.im)
      (hac : a.im≠c.im) (hbc : b.im≠c.im) : Agrees f a b c := by
    have hm : (b.im=1 ∧ c.im= -1) ∨ (b.im= -1 ∧ c.im=1) := by
      have hb' := row_y hb
      have hc' := row_y hc
      grind
    rcases hm with ⟨u,v⟩|⟨u,v⟩
    · exact three_levels hf he ha hb hc ha' u v
    exact (three_levels hf he ha hc hb ha' v u).flip
  have h0 : x.im=0 ∨ y.im=0 ∨ z.im=0 := by
    have ha := row_y hx
    have hb := row_y hy
    have hc := row_y hz
    grind
  rcases h0 with h|h|h
  · exact center hx hy hz h hxy hxz hyz
  · exact (center hy hz hx h hyz (Ne.symm hxy) (Ne.symm hxz)).cyc.cyc
  exact (center hz hx hy h (Ne.symm hxz) (Ne.symm hyz) hxy).cyc

theorem same_of_head (hc : m+n=i+j) (he : head r (halves m n) = head r (halves i j)) :
    SameOrder (rowModel r m n) (rowModel r i j) := by
  obtain ⟨f,hf⟩ := Warp.exists_of_card (Pos.halves m n) (Pos.halves i j)
    (by rw [halves_card,halves_card,hc])
  let e := fromMap (P:=rowModel r m n) (Q:=rowModel r i j) (act f)
    (fun _ => act_mem hf) (act_inj r hf) (by rw [rows_card,rows_card,hc])
  refine ⟨e,1,one_mul _,?_⟩
  intro a b c
  rw [one_mul]
  exact all_turns hf he a.property b.property c.property

end Rows

end OrderTypes

end Directions.Critical
