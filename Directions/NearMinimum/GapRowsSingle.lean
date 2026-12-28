module

public import Directions.NearMinimum.GapRowsCommon

/-!
# Common omissions with one missing point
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

theorem touch_equal
    (h : ∀ x ∈ V', ∀ y ∈ V', translate x V'=translate y V')
    (ha : q' ∈ translate a' V') (hb : q' ∈ translate b' V') :
    translate a' V'=translate b' V' := by
  obtain ⟨x,hx,ex⟩ := mem_translate_iff.mp ha
  obtain ⟨y,hy,ey⟩ := mem_translate_iff.mp hb
  have he : translate x (translate a' V')=translate x (translate b' V') := by
    rw [translate_trans,mul_comm x a',ex,←ey,←translate_trans,←h x hx y hy,
      translate_trans,mul_comm b' x,←translate_trans]
  simpa [translate_trans] using congrArg (translate x⁻¹) he

theorem fitted (hv : V'.card=3) (hq : M'.card+3 ≤ Q'.card)
    (hw : Q' ⊆ translate a' M' ∪ translate (a'*a') V') :
    Q'=translate a' M' ∪ translate (a'*a') V' := by
  apply eq_of_subset_of_card_le hw
  apply (card_union_le _ _).trans
  rwa [card_translate,card_translate,hv]

theorem fitted_card (hv : V'.card=3) (hm : m' ∈ M')
    (hq : M'.card+3 ≤ Q'.card)
    (hw : ∀ x ∈ A', Q' ⊆ translate x M' ∪ translate (x*x) V') :
    translate m' A' ⊆ Q' := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hz
  rw [fitted hv hq (hw x hx),mul_comm m' x]
  exact mem_union_left _ (mem_translate hm)

theorem vacancy (hv : V'.card=3) (ha : A'.Nonempty)
    (hw : ∀ x ∈ A', Q' ⊆ translate x M' ∪ translate (x*x) V') :
    Q'.card ≤ M'.card+3 := by
  obtain ⟨a,h⟩ := ha
  have := (card_le_card (hw a h)).trans (card_union_le _ _)
  rwa [card_translate,card_translate,hv] at this

theorem triple_single (hg : IsFiniteSubgroup H') (hsq : SquareBound G) (ha : A' ⊆ H')
    (hv : V'.card=3) (hs : V' ⊆ H') (hq : Q'.card=3)
    (hw : ∀ x ∈ A', Q' ⊆ translate x {m'} ∪ translate (x*x) V')
    (hl : 6≤A'.card) : 3∣H'.card ∧ A'.card ≤ 6 := by
  let B := A'.filter (fun a => a*m' ∉ Q')
  have hb : 3≤B.card := by
    have ht : (A'.filter (fun a => a*m' ∈ Q')).card ≤ Q'.card :=
      card_le_card_of_injOn (· * m') (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ he => mul_right_cancel he)
    have hh := card_filter_add_card_filter_not (s:=A') (fun a => a*m' ∈ Q')
    change _ + B.card = _ at hh
    omega
  have hit (a) (h : a ∈ A') (q) (h₁ : q ∈ Q') (h₂ : q ≠ a*m') :
      q ∈ translate (a*a) V' := by
    rcases mem_union.mp (hw a h h₁) with ht|ht
    · obtain ⟨x,hx,e⟩ := mem_translate_iff.mp ht
      exact (h₂ (by rw [←e,mem_singleton.mp hx])).elim
    exact ht
  have good (a) (h : a ∈ B) : Q'=translate (a*a) V' := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    apply eq_of_subset_of_card_le
    · exact fun _ h => hit a h₁ _ h (fun e => h₂ (e ▸ h))
    rw [card_translate,hv,hq]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
  obtain ⟨y,hy,he⟩ : ∃ y ∈ B, x*x≠y*y := by
    by_contra! hn
    have := hsq B (x*x) (fun _ h => (hn _ h).symm)
    omega
  obtain ⟨hd,hper⟩ := prime_cycle hg hs (by rw [hv];exact Nat.prime_three) he
    ((good x hx).symm.trans (good y hy))
  rw [hv] at hd
  have eq (a) (h : a ∈ A') : Q' ⊆ translate (a*a) V' := by
    obtain ⟨q,hq',hne⟩ := exists_mem_ne (show 1<Q'.card by omega) (a*m')
    have ht := touch_equal hper (show q ∈ translate (x*x) V' by rwa [←good x hx])
      (hit a h q hq' hne)
    rw [←ht,←good x hx]
  have hu := unpunctured hg hsq ha hv hs (k:=3) (by decide) le_rfl hq.ge eq
  refine ⟨hd,hu.trans ?_⟩
  simp only [ordinary,slots,ways,hd,↓reduceIte]
  split <;> decide

end Board

end CompleteViews

end Directions
