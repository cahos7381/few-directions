/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Marks

/-!
# Three-chord tables and the exactness criterion
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Trio
open EvenStep
open Complex (I)

def edge (w : ℂ) (e : ℕ × ℕ) : Finset ℂ := {w^e.1,w^e.2}

def sum (w : ℂ) (e : ℕ × ℕ) : ℂ := value (w^e.1) + value (w^e.2)

def valid (h : ℕ) (e : ℕ × ℕ) : Prop :=
  0<e.1 ∧ e.1<h ∧ 0<e.2 ∧ e.2<h

def distinguish (a b : ℕ × ℕ) : Prop := a.1≠b.1 ∧ a.1≠b.2

structure Table (h : ℕ) where
  a : ℕ × ℕ
  b : ℕ × ℕ
  c : ℕ × ℕ
  good : valid h a ∧ valid h b ∧ valid h c
  sep : distinguish a b ∧ distinguish a c ∧ distinguish b c
  nonzero : ¬h∣a.1+a.2
  ordinary : ¬h∣a.1*24

def A : Table 18 where
  a := (1,16)
  b := (2,8)
  c := (3,4)
  good := by unfold valid;decide
  sep := by unfold distinguish;decide
  nonzero := by decide
  ordinary := by decide

def B : Table 30 where
  a := (1,28)
  b := (2,14)
  c := (3,5)
  good := by unfold valid;decide
  sep := by unfold distinguish;decide
  nonzero := by decide
  ordinary := by decide

def C : Table 30 where
  a := (4,5)
  b := (2,21)
  c := (3,8)
  good := by unfold valid;decide
  sep := by unfold distinguish;decide
  nonzero := by decide
  ordinary := by decide

theorem powers (hw : IsPrimitiveRoot w h) (j : ℕ) : (w^j)^h=1 := by
  rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]

theorem separate (hw : IsPrimitiveRoot w h) {a b : ℕ × ℕ} (ha : valid h a)
    (hb : valid h b) (hs : distinguish a b) : edge w a ≠ edge w b := by
  intro he
  have h : w^a.1 ∈ edge w b := by rw [←he];exact mem_insert_self _ _
  simp only [edge,mem_insert,mem_singleton] at h
  exact h.elim (fun e => hs.1 (hw.pow_inj ha.2.1 hb.2.1 e))
    (fun e => hs.2 (hw.pow_inj ha.2.1 hb.2.2.2 e))

theorem sum_nonzero (hx : x≠1) (hy : y≠1) (h : x*y≠1) :
    value x+value y ≠ 0 := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  intro he
  apply h
  unfold value at he
  field_simp at he
  linear_combination -he/2

namespace Table

def pattern (D : Table h) (w : ℂ) : Finset (Finset ℂ) := {edge w D.a,edge w D.b,edge w D.c}

def number (D : Table h) (w : ℂ) : ℝ := (sum w D.a).im

def equal (D : Table h) (w : ℂ) : Prop := sum w D.b=sum w D.a ∧ sum w D.c=sum w D.a

theorem pos (D : Table h) : 0<h := D.good.1.1.trans D.good.1.2.1

theorem count (D : Table h) (hw : IsPrimitiveRoot w h) : (D.pattern w).card=3 := by
  obtain ⟨ha,hb,hc⟩ := D.good
  obtain ⟨h₁,h₂,h₃⟩ := D.sep
  have hab := separate hw ha hb h₁
  have hac := separate hw ha hc h₂
  have hbc := separate hw hb hc h₃
  have hnot : edge w D.a ∉ ({edge w D.b,edge w D.c} : Finset _) := by simp [hab,hac]
  rw [pattern,card_insert_of_notMem hnot,card_pair hbc]

theorem from_chord (D : Table h) (hw : IsPrimitiveRoot w h) {c : ℝ} (hc : c≠0)
    (ht : Through (pole c) (w^D.a.1) (w^D.a.2)) : c=D.number w := by
  obtain ⟨ha,hb,hc',hd⟩ := D.good.1
  have e := (value_iff hc (hw.pow_ne_one_of_pos_of_lt ha.ne' hb)
    (hw.pow_ne_one_of_pos_of_lt hc'.ne' hd)).mp ht
  rw [number,sum,e]
  simp

theorem nonvanish (D : Table h) (hw : IsPrimitiveRoot w h) : D.number w≠0 := by
  intro he
  have h := pure D.pos (powers hw D.a.1) (powers hw D.a.2)
  unfold number sum at he
  rw [he,Complex.ofReal_zero,mul_zero] at h
  obtain ⟨ha,hb,hc,hd⟩ := D.good.1
  exact sum_nonzero (hw.pow_ne_one_of_pos_of_lt ha.ne' hb)
    (hw.pow_ne_one_of_pos_of_lt hc.ne' hd)
    (fun e => D.nonzero ((hw.pow_eq_one_iff_dvd _).mp ((pow_add _ _ _).trans e))) h

theorem exact_table (D : Table h) (hw : IsPrimitiveRoot w h) (hs : D.equal w) :
    (solutions (D.number w)).ncard=3 ∧ labels (D.number w)=(D.pattern w : Set _) := by
  have hc := D.nonvanish hw
  have all (e : ℕ × ℕ) (he : valid h e) (hk : sum w e=sum w D.a) :
      edge w e ∈ labels (D.number w) := by
    apply mark_of_sum D.pos hc (powers hw _) (powers hw _)
      (hw.pow_ne_one_of_pos_of_lt he.1.ne' he.2.1)
      (hw.pow_ne_one_of_pos_of_lt he.2.2.1.ne' he.2.2.2)
    exact hk.trans (pure D.pos (powers hw _) (powers hw _))
  have head := all _ D.good.1 rfl
  have hbad : ¬(D.number w=2 ∨ D.number w= -2) := by
    intro hd
    have he := quarter_root hd head (show w^D.a.1 ∈ edge w D.a from mem_insert_self _ _)
    rw [←pow_mul] at he
    exact D.ordinary ((hw.pow_eq_one_iff_dvd _).mp he)
  have hsub : (D.pattern w : Set _) ⊆ labels (D.number w) := by
    intro V hV
    simp only [mem_coe,pattern,mem_insert,mem_singleton] at hV
    rcases hV with rfl|rfl|rfl
    · exact head
    · exact all _ D.good.2.1 hs.1
    exact all _ D.good.2.2 hs.2
  have hfin : (labels (D.number w)).Finite := (finite hc).image _
  have hle := at_most_three hc (fun h => hbad (.inl h)) (fun h => hbad (.inr h))
  have hle' : (labels (D.number w)).ncard ≤ (solutions (D.number w)).ncard :=
    Set.ncard_image_le (finite hc)
  have hlo := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset,D.count hw] at hlo
  refine ⟨hle.antisymm (hlo.trans hle'), (Set.eq_of_subset_of_ncard_le hsub ?_ hfin).symm⟩
  rw [Set.ncard_coe_finset,D.count hw]
  exact hle'.trans hle

end Table

end Trio

end Cotangent

