module

public import Lift30.Background.Structure.BloomModel

/-!
# The cutoff m+2 for bounded least orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

def Bounded (n m : ℕ) (b : ℕ) := ∀ P : Finset ℂ, P.card=n → (lines P).card=m →
  ∀ N : ℕ, ExactOrder P N → N≤b

theorem positive (he : OnEllipse P) (hn : 5≤P.card) : 0<(lines P).card := by
  obtain ⟨F,-,-,-,hi⟩ := Wiring.Local.shear_zero P
  have hl := n_lower (P:=P.image F) ⟨he.general.image_affine F,hi⟩
    (by rw [card_image_of_injective _ F.injective];omega)
  rw [card_image_of_injective _ F.injective,card_lines,card_codes_affine,←card_lines] at hl
  omega

theorem Rigid.bound (f : Rigid n m) (hn : 5≤n) : Bounded n m (m+2) := by
  intro P hp hm N hN
  have he := hN.fits.ellipse hN.1
  rcases f.fit hn hp he hm with h|h
  · have := positive he (by omega)
    exact le_trans (hN.min (by omega) h) (by omega)
  exact hN.min (by omega) h

theorem Bounded.rigid (f : Bounded n m k) (hn : 5≤n) : Rigid n m := by
  apply (outside_iff hn).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨P,hp,he,hm,hx,-⟩
  obtain ⟨F,A,hF,hu,h₁⟩ := as_circle he (by omega)
  have ha : (coords A).card=n := by rw [←hF,card_image_of_injective _ F.injective,hp]
  have hl : (lines (coords A)).card=m := by
    rw [←hF,card_lines,card_codes_affine,←card_lines,hm]
  have hk : ¬FitsOrder (coords A) k.factorial := by
    rintro ⟨L,hL⟩
    apply hx k.factorial (Nat.factorial_pos _)
    refine ⟨F.trans L,?_⟩
    rw [←hF,image_image] at hL
    exact hL
  obtain ⟨g,hg,-,N,hN,ht⟩ := large_copy hu (by omega) (mem_coords.mpr h₁) hk
  exact hN.not_ge (f _ (hg.numbers.1.trans ha) (hg.numbers.2.trans hl) _ ht)

theorem cutoff (hn : 5≤n) :
    (∃ k, Bounded n m k) ↔ Bounded n m (m+2) :=
  ⟨fun ⟨_,hf⟩ => (hf.rigid hn).bound hn,fun hf => ⟨_,hf⟩⟩

theorem infinite_iff (hn : 5≤n) :
    (classes n m).Infinite ↔ ∀ k, ∃ P : Finset ℂ, P.card=n ∧ (lines P).card=m ∧
      ∃ N, ExactOrder P N ∧ k<N := by
  constructor
  · intro hi k
    by_contra! he
    have hh : Bounded n m k := he
    exact hi ((hh.rigid hn).finite hn)
  intro he hf
  obtain ⟨P,hp,hm,N,hN,hk⟩ := he (m+2)
  exact hk.not_ge (((finite_iff hn).mp hf).bound hn P hp hm N hN)

end Turn.Moduli

end Directions
