module

public import Lift30.Background.Rigidity.Escape28ClockDensity

/-!
# Five-direction records on a finite time horizon

A linear upper bound on the number of observed points suffices. No
lower bound and no global bound on the number of directions are needed.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {q K D T : ℕ} {f : ℂ → ℂ}

def horizon (q K D : ℕ) : ℕ := 1+q*(Sift.viewLimit (q*D^2) (q*K^5))

def tickets (T : ℕ) (G : ℕ → Finset ℂ) : Finset Sift.Five :=
  (range T).biUnion fun i => Sift.words (G i)

theorem tickets_card {G : ℕ → Finset ℂ} (h : ∀ i < T, (G i).card ≤ K) :
    (tickets T G).card ≤ T*K^5 := by
  unfold tickets
  apply card_biUnion_le.trans
  rw [← card_range T,← smul_eq_mul,← sum_const]
  simp only [card_range]
  apply sum_le_sum
  intro i hi
  rw [Sift.words_card]
  exact Nat.pow_le_pow_left (h i (mem_range.mp hi)) _

theorem horizon_count (hq : 0 < q) (ht : horizon q K D ≤ T)
    (hp : General P) (hn : P.card ≤ D*T) {G : ℕ → Finset ℂ}
    (hg : ∀ i < T, (G i).card ≤ K) (f : ℂ → ℂ) :
    q*(Sift.frames P (tickets T G) f).card < T^2 := by
  let E := Sift.frames P (tickets T G) f
  have hs : E ⊆ P ×ˢ P := filter_subset ..
  have h₀ : E.card ≤ P.card^2 := (card_le_card hs).trans_eq (by rw [card_product,sq])
  have ht' : 0 < T := by unfold horizon at ht; omega
  by_contra! he
  change T^2 ≤ q*E.card at he
  have hj : T ≤ q*P.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact he.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h₀)
  have hn' : Sift.viewLimit (q*D^2) (q*K^5) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ hq
    unfold horizon at ht
    omega
  have h' := Sift.frames_few hp hn' ((tickets_card hg).trans
    ((Nat.mul_le_mul_right _ hj).trans_eq (show q*P.card*K^5=q*K^5*P.card by ring))) f
  change q*D^2*E.card < P.card^2 at h'
  have hk : P.card^2 ≤ D^2*T^2 :=
    (Nat.pow_le_pow_left hn 2).trans_eq (by rw [mul_pow])
  exact h'.not_ge (hk.trans ((Nat.mul_le_mul_left (D^2) he).trans_eq (by ring)))

def InColumn (P : Finset ℂ) (f : ℂ → ℂ) (G : Finset ℂ) (x y : ℂ) :=
  ∃ z, Sift.Frame P x (f x) y z ∧ Sift.word x (f x) y z ∈ Sift.words G

theorem grid_sparse (hq : 0 < q) (ht : horizon q K D ≤ T)
    (hp : General P) (hn : P.card ≤ D*T) {G : ℕ → Finset ℂ}
    (hg : ∀ i < T, (G i).card ≤ K) (f : ℂ → ℂ)
    {A : Finset (ℕ × ℕ)} (hi : ∀ a ∈ A, a.1 < T)
    {p : ℕ × ℕ → ℂ × ℂ} (hj : Set.InjOn p ↑A)
    (he : ∀ a ∈ A, InColumn P f (G a.1) (p a).1 (p a).2) :
    q*A.card < T^2 := by
  apply lt_of_le_of_lt _ (horizon_count hq ht hp hn hg f)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn p _ hj
  intro a ha
  obtain ⟨z,hf,hw⟩ := he a ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hf.left,hf.right⟩,z,hf,
    mem_biUnion.mpr ⟨a.1,mem_range.mpr (hi a ha),hw⟩⟩

end Directions.BandGap.Escape28.Clock
