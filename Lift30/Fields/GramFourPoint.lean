/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramSmall
/-!
# The four-point endpoint with four restricted products
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes


def Symmetric (P : Finset ℂ) : Prop := ∀ x∈P, -x∈P

private theorem mate (hne : x≠w) (hy : y≠0) (hz : z≠0)
    (h₁ : y*w=x*z) (h₂ : z*w=x*y) : -x=w := by
  have he : x^2=w^2 := by
    apply mul_right_cancel₀ (mul_ne_zero hy hz)
    calc
      _ = (x*z)*(x*y) := by ring
      _ = (y*w)*(z*w) := by rw [h₁,h₂]
      _ = _ := by ring
  exact neg_eq_iff_eq_neg.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne)

private theorem option (hu : UnitSet P) (hy : y∈P) (hz : z∈P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    y*z=x*w ∨ y*z∈products P \ {x*y,x*z,x*w} := by
  by_cases he : y*z=x*w
  · exact .inl he
  refine .inr (mem_sdiff.mpr ⟨included hu hy hz hyz,?_⟩)
  simp only [mem_insert,mem_singleton]
  rintro (h|h|h)
  · rw [mul_comm x y] at h
    exact hxz ((mul_left_cancel₀ (unit_ne (hu _ hy)) h).symm)
  · exact hxy ((mul_right_cancel₀ (unit_ne (hu _ hz)) h).symm)
  exact he h

theorem symmetric_of_four (hu : UnitSet P) (hn : P.card=4) (hm : (products P).card≤4) :
    Symmetric P := by
  intro x hx
  obtain ⟨y,z,w,hyz,hyw,hzw,he⟩ := card_eq_three.mp
    (show (P.erase x).card=3 by rw [card_erase_of_mem hx,hn])
  have hy := mem_erase.mp (show y∈P.erase x by rw [he];simp)
  have hz := mem_erase.mp (show z∈P.erase x by rw [he];simp)
  have hw := mem_erase.mp (show w∈P.erase x by rw [he];simp)
  have hxy := hy.1.symm
  have hxz := hz.1.symm
  have hxw := hw.1.symm
  have hy' := unit_ne (hu _ hy.2)
  have hz' := unit_ne (hu _ hz.2)
  have hw' := unit_ne (hu _ hw.2)
  let M : Finset ℂ := {x*y,x*z,x*w}
  have hs : M⊆products P :=
    insert_subset_iff.mpr ⟨included hu hx hy.2 hxy,insert_subset_iff.mpr
      ⟨included hu hx hz.2 hxz,singleton_subset_iff.mpr (included hu hx hw.2 hxw)⟩⟩
  have hi {u v : ℂ} (h : x*u=x*v) : u=v := mul_left_cancel₀ (unit_ne (hu _ hx)) h
  have hc : M.card=3 := card_eq_three.mpr
    ⟨_,_,_,mt hi hyz,mt hi hyw,mt hi hzw,rfl⟩
  have ht : (products P \ M).card≤1 := by rw [card_sdiff_of_subset hs,hc];omega
  have h₁ : y*z=x*w ∨ y*z∈products P \ M := option hu hy.2 hz.2 hxy hxz hyz
  have h₂ : y*w=x*z ∨ y*w∈products P \ M := by
    simpa only [M,mem_sdiff,mem_insert,mem_singleton,or_assoc,or_left_comm,or_comm] using
      (option (w:=z) hu hy.2 hw.2 hxy hxw hyw)
  have h₃ : z*w=x*y ∨ z*w∈products P \ M := by
    simpa only [M,mem_sdiff,mem_insert,mem_singleton,or_assoc,or_left_comm,or_comm] using
      (option (w:=y) hu hz.2 hw.2 hxz hxw hzw)
  rcases h₁ with h₁|h₁
  · rcases h₂ with h₂|h₂
    · have hp := mate hxy hz' hw' ((mul_comm ..).trans h₁) ((mul_comm ..).trans h₂)
      exact hp.symm ▸ hy.2
    rcases h₃ with h₃|h₃
    · have hp := mate hxz hy' hw' h₁ ((mul_comm ..).trans h₃)
      exact hp.symm ▸ hz.2
    exact (hyz (mul_right_cancel₀ hw' (card_le_one_iff.mp ht h₂ h₃))).elim
  rcases h₂ with h₂|h₂
  · rcases h₃ with h₃|h₃
    · have hp := mate hxw hy' hz' h₂ h₃
      exact hp.symm ▸ hw.2
    have hi := card_le_one_iff.mp ht h₁ h₃
    rw [mul_comm y z] at hi
    exact (hyw (mul_left_cancel₀ hz' hi)).elim
  exact (hzw (mul_left_cancel₀ hy' (card_le_one_iff.mp ht h₁ h₂))).elim

end Directions.BandGap.Lift.Drop.Gram
