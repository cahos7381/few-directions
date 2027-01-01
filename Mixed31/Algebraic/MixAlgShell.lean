/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgRuns

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Bounding end points by the one-step outer shell. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

theorem shell (Q : Fin D → ℂˣ) (j m : ℕ) :
    levels Q (j+m) \ levels Q j ⊆ (levels Q (j+1) \ levels Q j)*levels Q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x hx
    obtain ⟨hx,hne⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp (Shape.split hx)
    have hs := mem_values.mp hz
    by_cases h : y∈levels Q j
    · refine Finset.mem_mul.mpr ⟨y*z,mem_sdiff.mpr ⟨?_,hne⟩,1,Wulff.one Q _,mul_one _⟩
      rw [mul_comm]
      exact step hs h
    obtain ⟨w,hw,t,ht,rfl⟩ := Finset.mem_mul.mp (ih (mem_sdiff.mpr ⟨hy,h⟩))
    exact Finset.mem_mul.mpr ⟨w,hw,z*t,step hs ht,by rw [mul_assoc,mul_comm z]⟩

theorem shell_size (Q : Fin D → ℂˣ) (j m : ℕ) :
    size Q (j+m)-size Q j ≤ (size Q (j+1)-size Q j)*size Q m := by
  have he := (card_le_card (shell Q j m)).trans card_mul_le
  have hs : levels Q j ⊆ levels Q (j+m) := by
    rw [levels_eq,levels_eq]
    exact pow_subset_pow_right (mem_insert_self ..) (Nat.le_add_right ..)
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset (incl Q j)] at he
  have hc := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_sub (card_le_card hs),Nat.cast_mul,Nat.cast_sub (card_le_card (incl Q j))] at hc
  exact hc

theorem tip_count (hx : x∈levels Q m) (hu : x*u∈levels Q m) :
    (tips u (levels Q n)).card+(levels Q n).card ≤ (levels Q (n+m)).card := by
  let T := levels Q n
  let E := tips u T
  have h₀ := Wulff.nonzero hx
  have h₁ := Wulff.nonzero hu
  have hd : Disjoint (E.image (·*(x*u))) (T.image (·*x)) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,he⟩ := mem_image.mp hz
    rw [mul_comm x,←mul_assoc] at he
    have he' := mul_right_cancel₀ h₀ he
    exact (mem_filter.mp ha).2 (he' ▸ hb)
  have hs : E.image (·*(x*u)) ∪ T.image (·*x) ⊆ levels Q (n+m) := by
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      exact multiply (mem_filter.mp ht).1 hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact multiply ht hx
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ (mul_left_injective₀ h₁),
    card_image_of_injective _ (mul_left_injective₀ h₀)] at hc
  exact hc

theorem tip_bound (hx : x∈levels Q m) (hu : x*u∈levels Q m) (c j : ℕ) :
    ((tips u (levels Q (j+c))).card:ℝ) ≤
      (size Q (j+1)-size Q j)*size Q (c+m) := by
  apply le_trans _ (shell_size Q j (c+m))
  rw [←Nat.add_assoc,le_sub_iff_add_le]
  apply (add_le_add_right (size_mono Q (Nat.le_add_right j c)) _).trans
  unfold size
  exact_mod_cast tip_count hx hu

theorem orbit_bound (hf : 0<f) (hx : x≠0)
    (hp : ∀ z∈phases f,x*z∈levels Q m) (n : ℕ) :
    f*((levels Q n).image (·^f)).card ≤ (levels Q (n+m)).card := by
  obtain ⟨R,hr,hs,hu⟩ := representatives hf (L:=levels Q n) (fun _ h => Wulff.nonzero h)
  have he : (levels Q n).image (·^f)⊆R.image (·^f) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,t,ht,rfl⟩ := Finset.mem_mul.mp (hs hz)
    exact mem_image.mpr ⟨t,ht,by rw [mul_pow,(phase_iff hf).mp hw,one_mul]⟩
  exact (Nat.mul_le_mul_left f ((card_le_card he).trans card_image_le)).trans
    (rep_bound hx hp hr hu)

end MixedMahler

end ComplexGap

end Directions.Critical
