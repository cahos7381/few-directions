/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleLedger

/-!
# A uniform transferred local test excludes a dense family of observations
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {g : Test}

theorem transfer_flex (q D : ℕ) :
    ∃ C W : ℕ, ∀ {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {g : Test} {B S T J : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      18*(4*(q+1))*B ≤ P.card → 0 < S → S ≤ P.card →
      S ≤ J*T → E ⊆ P.offDiag → Pass g P S T E → Test.Bound g P S C (J*W) →
      q*E.card < P.card^2 := by
  let a := 4*(q+1)
  let K := 2304*a
  let b := 2*D+1
  let C := 3*K*a
  let R := b*a
  refine ⟨C,2*K*R*a*(D+1),?_⟩
  intro P E g B S T J hc hb hd hn hs hs' hj hE hg htest
  let X := E.filter (Short P K)
  let U := X.filter fun e => Crowded P S C e.swap
  let Y := X.filter fun e => ¬Crowded P S C e.swap
  have hp : 0 < a := by unfold a;omega
  have hX (e) (he : e ∈ X) : Short P K e := (mem_filter.mp he).2
  have hY : Y ⊆ E := (filter_subset ..).trans (filter_subset ..)
  have h₁ : a*(Rich.richPairs P K).card ≤ P.card^2 := rich_charge hp hb hn
  have h₂ : a*U.card ≤ P.card^2 := by
    have hm : U.card*C ≤ K*(3*P.card^2) :=
      crowded_observer hc hs (fun _ hh => hX _ (mem_filter.mp hh).1)
        (fun _ hh => (mem_filter.mp hh).2)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*K by unfold K;positivity)
    calc
      _ = U.card*C := by unfold C;ring
      _ ≤ K*(3*P.card^2) := hm
      _ = _ := by ring
  have h₃ : a*(rare Y P R).card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by unfold b;omega)
    rw [←mul_assoc]
    apply (rare_size (hY.trans hE) R).trans
    apply (Nat.mul_le_mul_left _ hd).trans
    unfold b
    linarith only [Nat.zero_le (P.card^2)]
  have h₄ := (hg.mono hY).charge hc hd hs hs' hj (fun _ hh => hX _ (mem_filter.mp hh).1)
    (fun _ hh => (mem_filter.mp hh).2) htest
  have h₅ : E ⊆ Rich.richPairs P K ∪ U ∪ Y := by
    intro e hh
    by_cases hw : K ≤ Rich.occupancy P e.1 e.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hE hh,hw⟩))
    have hx : e ∈ X := mem_filter.mpr ⟨hh,hE hh,lt_of_not_ge hw⟩
    by_cases hu : Crowded P S C e.swap
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hu⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hu⟩)
  have h := Nat.mul_le_mul_left a ((card_le_card h₅).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _)))
  rw [mul_add,mul_add] at h
  have h₆ : a*E.card ≤ 4*P.card^2 := by omega
  unfold a at h₆
  rw [mul_assoc,add_mul,one_mul] at h₆
  by_cases hz : E.card = 0
  · rw [hz,mul_zero];exact pow_pos (hs.trans_le hs') _
  omega

theorem transfer_budget (q D : ℕ) :
    ∃ C W : ℕ, ∀ {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {g : Test} {B S : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      18*(4*(q+1))*B ≤ P.card → 0 < S → S ≤ P.card →
      E ⊆ P.offDiag → Transfer g P S E → Test.Bound g P S C W →
      q*E.card < P.card^2 := by
  obtain ⟨C,W,h⟩ := transfer_flex q D
  refine ⟨C,W,?_⟩
  intro P E g B S hc hb hd hn hs hs' he hg ht
  exact h hc hb hd hn hs hs' (J:=1) (T:=S) (by rw [one_mul]) he hg (by rwa [one_mul])

theorem ratio_transfer (q D : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {B S : ℕ} {α : ℝ},
      α ≠ 0 → α ≠ 1 →
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      (B+1)^M < S → S ≤ P.card → E ⊆ P.offDiag → Transfer (ratioTest α) P S E →
      q*E.card < P.card^2 := by
  obtain ⟨C,W,h⟩ := transfer_budget q D
  let H := 18*(4*(q+1))
  let A := ratioPower W C+1
  refine ⟨(W+H)+A,?_⟩
  intro P E B S α ha hb hc hl hd ht hs he hg
  have hB := positive_bound hl (show 0 < P.card by omega)
  have hw : (W+H)*(B+1)^A < S := by
    rw [pow_add] at ht
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le) ht
  have hn : H*B ≤ P.card := by
    apply le_trans _ (hw.le.trans hs)
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have hk : W*(B+1)^ratioPower W C < S :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) hw
  exact h hc hl hd hn (by omega) hs he hg (ratio_bound ha hb hl hk)

end Directions.BandGap.Lift.Angles
