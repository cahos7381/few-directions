module

public import Lift30.Background.Groups.BasisOptimize

/-!
# An exact all-order interval with prescribed consecutive directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Full

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M L₀ : ℕ}

theorem FullModel.universal (f : FullModel A n m a) (hn : 5≤n) (ha : 2≤a)
    (hg : IsPrimitiveRoot g N) (hm : m≤N) :
    A.image (g^·)⊆roots N ∧ arc g a⊆A.image (g^·) ∧
    (A.image (g^·)).card=n ∧ products (A.image (g^·))=shift g (arc g m) ∧
    (lines (A.image (g^·))).card=m ∧ ExactOrder (A.image (g^·)) N := by
  have hv := card_le_card f.span
  rw [f.size,card_range] at hv
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := f.data (by omega) hg hm
  exact ⟨h₁,h₂,h₃,h₄,h₅,Run.exact ha (by omega) (by omega) hg h₁ h₂⟩

theorem FullModel.orders (f : FullModel A n m a) (hn : 5≤n) (ha : 2≤a) (hp : 0<N) :
    Run.Order n m N ↔ m≤N := by
  constructor
  · rintro ⟨S,-,hm,hf⟩
    exact hm ▸ hf.fits.count hp
  intro h
  obtain ⟨-,-,hc,-,hm,he⟩ := f.universal hn ha (Complex.isPrimitiveRoot_exp N hp.ne') h
  exact ⟨_,hc,hm,he⟩

theorem orders (hn : 8≤n) (hl : 2*n≤m+3)
    (hu : m≤band n ∨ m%2=1 ∧ m≤oddBound n) (hp : 0<N) :
    Run.Order n m N ↔ m≤N := by
  rcases hu with h|⟨hm,h⟩
  · obtain ⟨_,f⟩ := quadratic hn hl h
    exact f.orders (by omega) (by omega) hp
  obtain ⟨_,f⟩ := quadratic_odd (by omega) hl hm h
  exact f.orders (by omega) (by omega) hp

theorem all_runs (hn : 8≤n) (hl : 2*n≤m+3)
    (hu : m≤band n ∨ m%2=1 ∧ m≤oddBound n) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hk : k≤n/4+1) : Run.Has g N n m k ↔ m≤N := by
  refine ⟨fun h => (Flank.host_bound hp h).2,fun hN => ?_⟩
  rcases hu with h|⟨hm,h⟩
  · obtain ⟨_,f⟩ := quadratic hn hl h
    exact f.has hp hg hN hk
  obtain ⟨_,f⟩ := quadratic_odd (by omega) hl hm h
  exact f.has hp hg hN (by omega)

end Turn.Full

end Directions
