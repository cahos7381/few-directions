module

public import Directions.NearMinimum.TriangleStaircase

/-!
# An obstruction from three distinct omitted hole images
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

theorem forced_pair {x y z m w : G} (hv : V'.card=3)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hy : w≠y*y) (hz : w≠z*z)
    (hs : y*y≠z*z)
    (h₁ : x*m/w ∈ V') (h₂ : y*m/w ∈ V') (h₃ : z*m/w ∈ V')
    (h₄ : x*m/(y*y) ∈ V') (h₅ : x*m/(z*z) ∈ V') :
    y*m/w=x*m/(y*y) := by
  have ht : V'={x*m/w,x*m/(y*y),x*m/(z*z)} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset h₁ (insert_subset h₄ (singleton_subset_iff.mpr h₅)))
    rw [hv]
    exact (card_eq_three.mpr ⟨_,_,_,fun h => hy (div_right_inj.mp h),
      fun h => hz (div_right_inj.mp h),fun h => hs (div_right_inj.mp h),rfl⟩).ge
  simp only [ht,mem_insert,mem_singleton] at h₂ h₃
  rcases h₂ with h|h|h
  · exact (hxy (mul_right_cancel (div_left_inj.mp h)).symm).elim
  · exact h
  rcases h₃ with he|he|he
  · exact (hxz (mul_right_cancel (div_left_inj.mp he)).symm).elim
  · have h₆ := (div_eq_div_iff_mul_eq_mul.mp h).trans
      (div_eq_div_iff_mul_eq_mul.mp he).symm
    apply (hyz _).elim
    apply mul_left_cancel (a:=m*(y*z))
    calc
      m*(y*z)*y = z*m*(y*y) := by ac_rfl
      _ = y*m*(z*z) := h₆.symm
      _ = m*(y*z)*z := by ac_rfl
  exact (hyz (mul_right_cancel (div_left_inj.mp (h.trans he.symm)))).elim

structure OneHole (A V Q : Finset G) (m : G) : Prop where
  three : V.card=3
  missed : ∀ x ∈ A, Q ⊆ translate x {m} ∪ translate (x*x) V
  allowed : ∀ x ∈ A, x*m/(x*x) ∉ V

namespace OneHole
variable (o : OneHole A' V' Q' m')
include o

theorem hit (ha : a' ∈ A') (hq : q' ∈ Q') (hn : q'≠a'*m') : q'/(a'*a') ∈ V' := by
  rcases mem_union.mp (o.missed a' ha hq) with ht|ht
  · obtain ⟨x,hx,e⟩ := mem_translate_iff.mp ht
    exact (hn (by rw [←e,mem_singleton.mp hx])).elim
  exact shifted.mp ht

theorem separate (ha : a' ∈ A') (hb : b' ∈ A') (ha' : a'*m'∈Q') (hne : a'≠b') :
    a'*a'≠b'*b' := by
  intro he
  apply o.allowed a' ha
  rw [he]
  exact o.hit hb ha' (fun h => hne (mul_right_cancel h))

theorem obstruct {x y z p : G} (hx : x∈A') (hy : y∈A') (hz : z∈A') (hp : p∈A')
    (h₁ : x*m'∈Q') (h₂ : y*m'∈Q') (h₃ : z*m'∈Q')
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hxp : x≠p) (hyp : y≠p) (hzp : z≠p) :
    False := by
  have ht {a b : G} (hb : b∈A') (ha : a*m'∈Q') (hn : a≠b) :=
    o.hit hb ha (fun h => hn (mul_right_cancel h))
  have h₄ := ht hp h₁ hxp
  have h₅ := ht hp h₂ hyp
  have h₆ := ht hp h₃ hzp
  have h₇ := forced_pair o.three hxy hxz hyz
    (o.separate hy hp h₂ hyp).symm (o.separate hz hp h₃ hzp).symm (o.separate hy hz h₂ hyz)
    h₄ h₅ h₆ (ht hy h₁ hxy) (ht hz h₁ hxz)
  have h₈ := forced_pair o.three hyz.symm hxz.symm hxy.symm
    (o.separate hy hp h₂ hyp).symm (o.separate hx hp h₁ hxp).symm (o.separate hy hx h₂ hxy.symm)
    h₆ h₅ h₄ (ht hy h₃ hyz.symm) (ht hx h₃ hxz.symm)
  exact hxz (mul_right_cancel (div_left_inj.mp (h₇.symm.trans h₈)))

end OneHole

end Board

end CompleteViews

end Directions
