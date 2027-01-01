/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareExits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# From the dyadic budget to a certificate on every block
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


theorem good_middle (hb : 0 < b) (ht : t ≤ s) (hx : ¬(x < 5*(2^s*b) ∨ M ≤ x+5*(2^s*b))) :
    inside M (2^t*b) (x/(2^t*b)) := by
  let v := 2^t*b
  let V := 2^s*b
  have hv : 0 < v := by unfold v;positivity
  have hv' : v ≤ V := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) ht)
  have hc := cell_bounds x hv
  rw [add_mul,one_mul] at hc
  change ¬(x < 5*V ∨ M ≤ x+5*V) at hx
  exact ⟨Nat.le_of_mul_le_mul_right (by omega : 4*v ≤ (x/v)*v) hv,
    show (x/v+5)*v ≤ M by rw [add_mul];omega⟩

theorem check_price (hb : 0 < b) (hx : x ∈ G) (h : ¬passes M b r s f x) :
    1 ≤ border M (5*(2^s*b)) x + 10000*profile M b r s G f x := by
  by_cases hbad : x < 5*(2^s*b) ∨ M ≤ x+5*(2^s*b)
  · rw [border,ite_eq_left hbad]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (profile_nonneg ..))
  rw [border,ite_eq_right hbad,zero_add]
  unfold passes at h
  push Not at h
  obtain ⟨t,ht,hh⟩ := h
  let v := 2^t*b
  have hi := good_middle hb (mem_Icc.mp ht).2 hbad
  have h₁ : 1/100 ≤ nine f v (x/v) := le_of_not_gt fun h => hh ⟨hi,h⟩
  have hf : (x/v+1)*v ≤ M :=
    (Nat.mul_le_mul_right v (by omega : x/v+1 ≤ x/v+5)).trans hi.2
  have hv : 0 < v := by unfold v;positivity
  have he : paint M G f v x = nine f v (x/v)^2 := by
    rw [paint,ite_eq_left ⟨hf,near_of_mem hx hv⟩]
  have hcost : paint M G f v x ≤ profile M b r s G f x :=
    single_le_sum (f:=fun i => paint M G f (2^i*b) x) (fun _ _ => paint_nonneg ..) ht
  rw [he] at hcost
  linarith only [hcost,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) h₁ 2]

def book (M b : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (t : ℕ) :=
  100000 * total M G f (2^t*b)

theorem ledger (hf : Monotone f) (hb : 0 < b) (hG : G ⊆ range M) (d : ℕ) :
    Ledger M b d G f (book M b G f) := by
  refine ⟨fun t => mul_nonneg (by norm_num) (total_nonneg ..),?_⟩
  intro r s hr _
  let E := G.filter (passes M b r s f)
  let Q := fails b r s E f
  let U := E.filter fun x => ¬Q x
  have hE : E ⊆ G := filter_subset ..
  have hc : ∀ x ∈ E, passes M b r s f x := fun _ hx => (mem_filter.mp hx).2
  refine ⟨U,(filter_subset ..).trans hE,?_,?_⟩
  · let V := 2^s*b
    let g := fun x => border M (5*V) x + 10000*profile M b r s G f x + flag Q x
    have h₁ (x : ℕ) : 0 ≤ border M (5*V) x + 10000*profile M b r s G f x :=
      add_nonneg (border_nonneg ..) (mul_nonneg (by norm_num) (profile_nonneg ..))
    have h₂ (x : ℕ) : 0 ≤ g x := add_nonneg (h₁ x) (flag_nonneg ..)
    have h₃ (x : ℕ) (hx : x ∈ G \ U) : 1 ≤ g x := by
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      by_cases hh : x ∈ E
      · have hq : Q x := by_contra fun hq => hn (mem_filter.mpr ⟨hh,hq⟩)
        unfold g
        rw [flag,ite_eq_left hq]
        exact le_add_of_nonneg_left (h₁ x)
      have hp : ¬passes M b r s f x := fun h => hh (mem_filter.mpr ⟨hx,h⟩)
      exact (check_price hb hx hp).trans (le_add_of_nonneg_right (flag_nonneg ..))
    have hs : (G \ U : Finset ℕ) ⊆ range M := sdiff_subset.trans hG
    have hu : ((G \ U).card:ℝ) ≤ ∑ x ∈ range M, g x := by
      calc
        _ = ∑ _x ∈ G \ U, (1:ℝ) := by simp
        _ ≤ ∑ x ∈ G \ U, g x := sum_le_sum h₃
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h₂ _)
    have h₄ := exits hf hb hE hc hr
    have h₅ := border_sum M (5*V)
    have h₆ : 0 ≤ ∑ x ∈ range M, profile M b r s G f x :=
      sum_nonneg fun _ _ => profile_nonneg ..
    have h₇ : (∑ t ∈ Icc r s, book M b G f t) =
        100000*∑ x ∈ range M, profile M b r s G f x := by
      simp only [book,total,profile,←mul_sum]
      rw [sum_comm]
    unfold g Q at hu
    simp only [sum_add_distrib,←mul_sum] at hu
    rw [h₇]
    change _ ≤ 12*(V:ℝ) + _
    push_cast at h₅
    linarith only [hu,h₄,h₅,h₆,Nat.cast_nonneg (α:=ℝ) V]
  intro x hx
  obtain ⟨he,hn⟩ := mem_filter.mp hx
  exact no_exit hf hb he (hc x he) hr hn

/-- Uniform over the finer and coarser scale cutoffs, the retained set,
and the rank function. -/
theorem gains (_hl : 4 ≤ l) (_hk : 4 ≤ k) (hB : 4 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ Gains l k B C := by
  have hp := reserve_nonneg l k B
  refine ⟨100000 * (2*(reserve l k B+1)),by positivity,?_⟩
  intro M b d G f p hb hG hf hnn h
  refine ⟨book M b G f,ledger hf hb hG d,?_⟩
  unfold book
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (total_budget hf hnn h hB hb d) (by norm_num)

end Directions.BandGap.Lift.Polar
