/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleSwitch

/-!
# One partner per anchor on almost every small block
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def changes (P : Finset ℂ) (S : ℕ) (J : Finset ℕ) (x : ℂ) (V : Finset ℂ) :=
  (V ×ˢ V).biUnion fun h =>
    J.filter (change P S ((h.1-x)-(h.2-x))) ∪ J.filter (change P S ((h.1-x)+(h.2-x)))

theorem changes_size (P : Finset ℂ) (S : ℕ) (J : Finset ℕ) (x : ℂ) (V : Finset ℂ) :
    (changes P S J x V).card ≤ 2*V.card^2 := by
  apply card_biUnion_le.trans
  rw [mul_comm (2:ℕ),sq,←card_product,←Nat.nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun h _ => (card_union_le ..).trans ?_
  exact Nat.add_le_add (change_count ..) (change_count ..)

theorem minimum {J : Finset ℕ} (hk : k ∈ J) (h : k ∉ changes P S J x U)
    (hu : U.Nonempty) (hs : (strip P S k).Nonempty) :
    ∃ p ∈ U, ∀ j ∈ strip P S k, ∀ w ∈ U,
      |level (tilt P j) (p-x)| ≤ |level (tilt P j) (w-x)| := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨p,hp,he⟩ := exists_min_image U (fun p => |level (tilt P i) (p-x)|) hu
  refine ⟨p,hp,fun j hj w hw => le_of_not_gt fun hh => h ?_⟩
  refine mem_biUnion.mpr ⟨(p,w),mem_product.mpr ⟨hp,hw⟩,?_⟩
  rcases order_change hi hj (he w hw) hh with hc|hc
  · exact mem_union_left _ (mem_filter.mpr ⟨hk,hc⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hk,hc⟩)

def Represents (P : Finset ℂ) (S k : ℕ) (x p : ℂ) :=
  p ∈ P ∧ ∀ j ∈ strip P S k, |tilt P j| ≤ 1 →
    ∀ u ∈ eligible P x (k/S*S*S) ((k/S+1)*S*S),
      x ≠ p ∧ |level (tilt P j) (p-x)| ≤ 128*|level (tilt P j) (u-x)|

def failure (P : Finset ℂ) (S k : ℕ) (x : ℂ) := ¬∃ p, Represents P S k x p

def pick (P : Finset ℂ) (S k : ℕ) (x : ℂ) :=
  if h : ∃ p, Represents P S k x p then h.choose else x

theorem pick_ok (h : ¬ failure P S k x) : Represents P S k x (pick P S k x) := by
  have he := not_not.mp h
  rw [pick,dite_eq_left he]
  exact he.choose_spec

theorem strip_bounds (hs : 0 < S) (hj : j ∈ strip P S k) :
    k/S*S*S ≤ j ∧ j < (k/S+1)*S*S := by
  have h := (mem_filter.mp hj).2
  rw [←h,Nat.div_div_eq_div_mul,mul_assoc,mul_assoc]
  exact ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul (by positivity : 0 < S*S)).mp
    (Nat.lt_succ_self _)⟩

def waste (n : ℕ) := 2*(3*depth n)^2

theorem failure_block (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hs : 0 < S)
    (J : Finset ℕ) (b : ℕ) :
    (J.filter fun k => k/S = b ∧ failure P S k x).card ≤ waste P.card := by
  obtain ⟨V,hv,hn,he⟩ := cover hc hx (b*S*S) ((b+1)*S*S)
  apply le_trans _ ((changes_size P S J x V).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2)))
  apply card_le_card
  intro k hk
  obtain ⟨hk,hb,hf⟩ := mem_filter.mp hk
  by_contra h
  apply hf
  rcases (strip P S k).eq_empty_or_nonempty with h₁|h₁
  · exact ⟨x,hx,fun j hj => False.elim (by simp [h₁] at hj)⟩
  rcases V.eq_empty_or_nonempty with h₂|h₂
  · refine ⟨x,hx,?_⟩
    intro j hj ht u hu
    have hh := strip_bounds hs hj
    rw [hb] at hu hh
    obtain ⟨p,hp,_⟩ := he _ (mem_range.mp (mem_filter.mp hj).1) ht hh.1 hh.2 _ hu
    simp [h₂] at hp
  obtain ⟨p,hp,hmin⟩ := minimum hk h h₂ h₁
  obtain ⟨hp',hne⟩ := eligible_point (hv hp)
  refine ⟨p,hp',?_⟩
  intro j hj ht u hu
  have hh := strip_bounds hs hj
  rw [hb] at hu hh
  obtain ⟨w,hw,hw'⟩ := he _ (mem_range.mp (mem_filter.mp hj).1) ht hh.1 hh.2 _ hu
  exact ⟨hne,(hmin _ hj _ hw).trans hw'⟩

end Directions.BandGap.Lift.Angles
