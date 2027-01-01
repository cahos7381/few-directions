/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.PowerMain
public import Power31.SharpLine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

/-- Exactly b points on a largest line. -/
def MaximumLine (P : Finset ℂ) (b : ℕ) : Prop :=
  LineBound P b ∧ ∃ X ⊆ P, Collinear ℝ (X : Set ℂ) ∧ X.card = b

variable {P X : Finset ℂ} {h j b n D : ℕ} {C : ℝ}

theorem MaximumLine.two (h : MaximumLine P b) (hn : 2 ≤ P.card) : 2 ≤ b := by
  obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have ht : Collinear ℝ (↑({x,y} : Finset ℂ) : Set ℂ) := by
    simpa using collinear_pair ℝ x y
  simpa [card_pair he] using h.1 {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) ht

theorem two_line_example (hn : 3 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ (slopes P).card ≤ n ∧ MaximumLine P 2 := by
  have h₀ : 0 < n := by omega
  have hu : Phase.UnitSet (roots n) := fun _ hx => roots_unit h₀ hx
  have ht := OneLayer.of_dense h₀ (Subset.refl (roots n)) (by rw [card_roots h₀];omega)
  obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp (show 1 < (roots n).card by rw [card_roots h₀];omega)
  refine ⟨roots n,card_roots h₀,?_,LineBound.of_general hu.general,
    {x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,card_pair he⟩
  · rw [card_slopes,card_lines,ht.card h₀]
  simpa using collinear_pair ℝ x y

theorem Diameter.trim (g : Diameter P X h j) (hj : 1 ≤ j) (hl : h+2*j ≤ n+1)
    (hu : n ≤ h+2*j) (hn : 2*j+2 ≤ n) :
    ∃ Q : Finset ℂ, Q.card = n ∧ (slopes Q).card ≤ (j+1)*n ∧
      MaximumLine Q (2*j+2) := by
  obtain ⟨Q,hX,hP,hQ⟩ := exists_subsuperset_card_eq g.sub (g.axis_size.le.trans hn)
    (by rw [g.size];exact hu)
  refine ⟨Q,hQ,?_,g.bound.mono hP,_,hX,?_,g.axis_size⟩
  · rw [card_slopes,card_lines]
    refine (card_le_card (codes_mono hP)).trans ?_
    rw [←card_lines]
    exact g.count.trans (by nlinarith only [Nat.mul_le_mul_left (j+1) hl,hj,Nat.one_le_pow 2 j hj])
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨0,1,?_⟩
  intro z hz
  change ∃ t : ℝ, z = t • (1:ℂ) + 0
  exact ⟨z.re, Complex.ext (by simp) (by simp [g.axis _ hz])⟩

theorem small_example (hb : 2 ≤ b) (hn : b+2 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ (slopes P).card ≤ b/2*n ∧ MaximumLine P b := by
  by_cases h : b = 2
  · simpa [h] using two_line_example (n:=n) (by omega)
  rcases Nat.mod_two_eq_zero_or_one b with he|he
  · let j := b/2-1
    have h₁ : b = 2*j+2 := by unfold j;omega
    let a := n-2*j+n%2
    have ha : Even a := by rw [Nat.even_iff];unfold a;omega
    obtain ⟨P,X,hP⟩ := diameter (h:=a) (by unfold a;omega) ha j
    have hh := hP.trim (n:=n) (by omega) (by unfold a;omega) (by unfold a;omega) (by omega)
    rwa [←h₁,show j+1=b/2 by omega] at hh
  have h₁ := sharp_line (D:=b/2) (n:=n) (by omega) (by omega)
  rw [show 2*(b/2)+1=b by omega] at h₁
  exact h₁

/-- The entire bounded part of the spectrum of maximum line sizes.
There is a polynomial gap above it, uniform in exponent on each strip. -/
theorem small_spectrum (hd : 1 ≤ D) :
    ∃ k : ℕ, 0 < k ∧ ∀ C : ℝ, (D:ℝ) ≤ C → C < D+1 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ b : ℕ, b^k < n →
        ((∃ P : Finset ℂ, P.card = n ∧ ((slopes P).card : ℝ) ≤ C*n ∧ MaximumLine P b)
          ↔ 2 ≤ b ∧ b ≤ 2*D+1) := by
  obtain ⟨k,hk,h⟩ := line_or_principal hd
  refine ⟨k,hk,?_⟩
  intro C hl hu
  obtain ⟨N,hN⟩ := h C hu
  refine ⟨N+2*D+3,?_⟩
  intro n hn b hb
  constructor
  · rintro ⟨P,rfl,hm,g⟩
    refine ⟨g.two (by omega),?_⟩
    rcases hN P (by omega) hm with ⟨⟨X,hX⟩,_⟩|⟨⟨Y,hy,hY,hs⟩,_⟩
    · obtain ⟨Z,hz,hZ,rfl⟩ := g.2
      exact hX.lines hd Z hz hZ
    exact (hb.not_ge (hs.trans (Nat.pow_le_pow_left (g.1 Y hy hY) k))).elim
  rintro ⟨h₂,hb'⟩
  obtain ⟨P,hP,hm,g⟩ := small_example (n:=n) h₂ (by omega)
  have h' : (slopes P).card ≤ D*n := hm.trans (Nat.mul_le_mul_right _ (by omega))
  exact ⟨P,hP,(show ((slopes P).card:ℝ) ≤ D*(n:ℝ) by exact_mod_cast h').trans
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)),g⟩

end Directions.BandGap.Lift.Power
