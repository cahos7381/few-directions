module

public import Directions.NearMinimum.SharpRowsTwo

/-!
# Every maximizing set has the same number of missing vertices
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

def puncture (n D k : ℕ) := if D=2 ∧ k=1 ∧ n%6=5 then 1 else 0

theorem puncture_forced (hg : IsFiniteSubgroup H') (hsq : SquareBound G)
    (ha : A' ⊆ H') (ha' : A'.Nonempty) (hv : V'.card=3) (hs : V' ⊆ H') (ho : 1∈V')
    (hn : 3≤n) (hd : 2≤D) (hk : 1≤k) (hl : k≤3)
    (ht : H'.card=n+M'.card) (hm : M'.card ≤ 2) (he : Disjoint A' M')
    (hq : D*M'.card+k ≤ Q'.card)
    (hw : ∀ x ∈ A', Q' ⊆ translate x M' ∪ translate (x*x) V')
    (hy : ∀ x ∈ A', ∀ m ∈ M', x*m/(x*x) ∉ V')
    (hr : topRows n D k ≤ (D-1)*fullSize n M'.card+A'.card) :
    M'.card=puncture n D k := by
  unfold topRows at hr
  have hu := vacancy hv ha' hw
  have hb : 4-k ≤ extra n D k := extra_bound hk hl
  obtain h|h|h : M'.card=0 ∨ M'.card=1 ∨ M'.card=2 := by omega
  · rw [h,add_zero] at ht
    rw [h,mul_zero,zero_add] at hq
    have hw' (x) (hx : x ∈ A') : Q' ⊆ translate (x*x) V' := by
      simpa [card_eq_zero.mp h,translate] using hw x hx
    have hc := unpunctured hg hsq ha hv hs hk hl hq hw'
    rw [ht] at hc
    unfold puncture
    split
    next hx =>
      have hp : ¬Even n := by rw [Nat.even_iff];omega
      have h₃ : ¬3∣n := by omega
      simp [ordinary,ways,slots,hp,h₃,hx.2.1] at hc
      simp [h,fullSize,extra,hx.1,hx.2.1,hx.2.2] at hr
      omega
    exact h
  · rw [h,mul_one] at hq
    rw [h] at hu ht
    have hf : (D-1)*n=(D-1)*fullSize n M'.card+(D-1)*2 := by
      rw [←Nat.mul_add,h]
      have : n=fullSize n 1+2 := by simp [fullSize];omega
      exact congrArg ((D-1)*·) this
    rw [hf,add_assoc] at hr
    obtain ⟨w,hw'⟩ := card_eq_one.mp h
    have o : OneHole A' V' Q' w :=
      ⟨hv,by rwa [←hw'],fun x hx => hy x hx w (by simp [hw'])⟩
    have hc := o.exactly_three (by omega) (by omega)
    have ht' := o.must_six hg hsq ha hs (by omega) (by omega)
    unfold puncture
    split <;> omega
  rw [h] at hq hu ht hr
  have hk₀ : k=1 := by omega
  have hd₀ : D=2 := by omega
  rw [hd₀,hk₀] at hr hb
  simp only [fullSize,show (2:ℕ)≠0 by decide,↓reduceIte,show 2-1=1 by decide,one_mul] at hr
  by_cases hp : Even n
  · have h₁ := double_hole hg ha h he hv ho (by omega : 5 ≤ Q'.card) hw
    have h₂ : 6≤extra n 2 1 := by
      apply le_trans _ extra_ordinary
      simp [ordinary,ways,slots,hp]
    omega
  have h₁ : ¬Even H'.card := by rw [Nat.even_iff] at hp ⊢;omega
  have h₂ := two_unique hg h₁ ha h hv (by omega : 5 ≤ Q'.card) hw
  omega

end Board

end CompleteViews

end Directions
