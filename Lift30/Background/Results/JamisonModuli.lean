module

public import Lift30.Background.Structure.BloomOrders

/-!
# Affine classes of all ellipse sets with a prescribed number of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Moduli Cardinal

/-- A criterion for every n ≥ 5 and every direction count, including unrealizable counts. -/
theorem jamison_ellipse_finite (hn : 5≤n) :
    (Moduli.classes n m).Finite ↔
      (m+5≤2*n ∧ ¬∃ p, Nat.Prime p ∧ Odd p ∧ p∣m ∧ 2*n≤m+m/p) ∨
      (m+4=2*n ∧ Nat.Prime (n-2) ∧ ∀ d, 1<d → Odd d → d∣n-1 → Nat.Prime d) ∨
      n.choose 2 < m :=
  Moduli.finite_iff hn

theorem jamison_four_finite (hn : 5≤n) :
    (Moduli.classes n (2*n-4)).Finite ↔
      Nat.Prime (n-2) ∧ ∀ d, 1<d → Odd d → d∣n-1 → Nat.Prime d :=
  four_iff hn

/-- In the infinite case there are continuum many classes even after discarding
every subset of every affine regular polygon. -/
theorem jamison_ellipse_continuum (hn : 5≤n) (hi : (Moduli.classes n m).Infinite) :
    Cardinal.mk (Moduli.outside n m)=𝔠 ∧ Cardinal.mk (Moduli.classes n m)=𝔠 :=
  (family_of_not_rigid hn (fun h => hi (h.finite hn))).many hn

theorem jamison_ellipse_catalogue (hn : 5≤n) (hm : 0<m) (hf : (Moduli.classes n m).Finite) :
    Moduli.classes n m=↑(Moduli.host n m m ∪ Moduli.host n m (m+2)) :=
  ((Moduli.finite_iff hn).mp hf).catalogue hn hm

theorem jamison_ellipse_escapes (hn : 5≤n) :
    (Moduli.classes n m).Finite ↔ Moduli.outside n m=∅ :=
  (Moduli.finite_iff hn).trans (Moduli.outside_iff hn).symm

theorem jamison_ellipse_bounded (hn : 5≤n) :
    (Moduli.classes n m).Finite ↔
      ∀ P : Finset ℂ, P.card=n → (lines P).card=m → ∀ N, ExactOrder P N → N≤m+2 :=
  (Moduli.finite_iff hn).trans ⟨fun h => h.bound hn,fun h => Moduli.Bounded.rigid h hn⟩

theorem jamison_ellipse_unbounded (hn : 5≤n) :
    (Moduli.classes n m).Infinite ↔ ∀ k, ∃ P : Finset ℂ, P.card=n ∧ (lines P).card=m ∧
      ∃ N, ExactOrder P N ∧ k<N :=
  Moduli.infinite_iff hn

theorem jamison_ellipse_copy (hu : UnitSet S) (hp : 5≤S.card) (h₁ : 1∈S)
    (he : Moduli.Escapes S) (k : ℕ) :
    ∃ f : ℂ → ℂ, Set.InjOn f ↑S ∧ UnitSet (S.image f) ∧ f 1=1 ∧
      (∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, a*b=c*d ↔ f a*f b=f c*f d) ∧
      (S.image f).card=S.card ∧ (lines (S.image f)).card=(lines S).card ∧
      ∃ N, k<N ∧ ExactOrder (S.image f) N := by
  obtain ⟨f,u,hf,ht⟩ := large_copy hu hp h₁ (he _ (Nat.factorial_pos k))
  exact ⟨f,u.inj,u.target,hf,u.agree,u.numbers.1,u.numbers.2,ht⟩

end Directions
