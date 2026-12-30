/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePencil

/-!
# Counting pairs visible in a local angular configuration
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

/-- A local test can use any finite configuration in the angular interval. -/
abbrev Test := Finset ℂ → Finset (ℂ × ℂ)

def Test.Bound (g : Test) (P : Finset ℂ) (S C q : ℕ) :=
  ∀ Q ⊆ P, Q.card ≤ C*S → q*(g Q).card ≤ S^2

def sightings (g : Test) (P : Finset ℂ) (S C : ℕ) (p : ℂ) :=
  ((bins (lines P).card S).filter fun k =>
    (sector P S p k).card ≤ C*S).biUnion fun k => g (sector P S p k)

def eyes (g : Test) (P : Finset ℂ) (S C : ℕ) (e : ℂ × ℂ) :=
  (P.filter fun p => e ∈ sightings g P S C p).card

variable {g : Test}

theorem sighting (h : Short P K (x,p)) (hc : ¬Crowded P S C (p,x))
    (hg : e ∈ g (sector P S p (tick P p x/S))) :
    e ∈ sightings g P S C p :=
  mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨short_bin h.swap _,le_of_not_gt hc⟩,hg⟩

theorem Test.Bound.sightings (h : Test.Bound g P S C q)
    (hd : (lines P).card ≤ D*P.card) (hs : S ≤ P.card) (p : ℂ) :
    q*(Angles.sightings g P S C p).card ≤ (D+1)*P.card*S := by
  let J := (bins (lines P).card S).filter fun k => (sector P S p k).card ≤ C*S
  calc
    _ ≤ q*∑ k ∈ J, (g (sector P S p k)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _ ∈ J, S^2 := by
      rw [mul_sum]
      exact sum_le_sum fun _ hk => h _ (filter_subset ..) (mem_filter.mp hk).2
    _ ≤ (bins (lines P).card S).card*S*S := by
      rw [sum_const,smul_eq_mul,sq,mul_assoc]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    _ ≤ _ := Nat.mul_le_mul_right _ (bins_size hd hs)

theorem Test.Bound.eyes (h : Test.Bound g P S C q)
    (hd : (lines P).card ≤ D*P.card) (hs : S ≤ P.card) :
    q * ∑ e ∈ P ×ˢ P, Angles.eyes g P S C e ≤ (D+1)*P.card^2*S := by
  have he : ∑ e ∈ P ×ˢ P, Angles.eyes g P S C e =
      ∑ p ∈ P, ((P ×ˢ P).filter fun e => e ∈ Angles.sightings g P S C p).card := by
    unfold Angles.eyes
    simp only [card_filter]
    rw [sum_comm]
  rw [he,mul_sum]
  apply le_trans (b:=∑ _ ∈ P, (D+1)*P.card*S)
  · apply sum_le_sum
    intro p _
    apply le_trans _ (h.sightings hd hs p)
    apply Nat.mul_le_mul_left
    exact card_le_card fun _ he => (mem_filter.mp he).2
  rw [sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

def ratioTest (α : ℝ) : Test := fun Q => Rich.triples Q α

def ratioPower (q C : ℕ) := Rich.power ((C^2*q)^2)

theorem ratio_bound {α : ℝ} (ha : α ≠ 0) (hb : α ≠ 1) (hl : LineBound P B)
    (hn : q*(B+1)^ratioPower q C < S) : Test.Bound (ratioTest α) P S C q := by
  intro Q hq hs
  by_contra! he
  have h₀ : (ratioTest α Q).card ≤ Q.card^2 :=
    (card_le_card (filter_subset ..)).trans_eq (by rw [card_product,sq])
  have hj : S ≤ q*Q.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact he.le.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h₀)
  have hh : (B+1)^ratioPower q C < Q.card :=
    lt_of_not_ge (fun h => hn.not_ge (hj.trans (Nat.mul_le_mul_left q h)))
  have h' := Rich.sparse_triples ha hb (hl.mono hq) hh
  have hm := Nat.pow_le_pow_left hs 2
  rw [mul_pow] at hm
  apply h'.not_ge
  rw [mul_assoc]
  exact hm.trans (Nat.mul_le_mul_left _ he.le)

end Directions.BandGap.Lift.Angles
