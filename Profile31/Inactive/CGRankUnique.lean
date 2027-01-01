/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankPeriod
public import Lehmer31.Fixed.CGFixed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Intrinsic uniqueness of the exponent and separation from the logarithmic regime. -/

namespace ComplexGap

namespace Rank

variable {T : Finset Point} {p : Point} {d j k e L C : ℕ}

def Law (T : Finset Point) (d : ℕ) := (d=0 ∧ FiniteLaw T) ∨ PowerLaw T d

theorem finite_not_power (h : FiniteLaw T) (hd : PowerLaw T d) : False := by
  obtain ⟨m,hm,he⟩ := h.period
  obtain ⟨A,ha,hz⟩ := (he (m+1) (by omega)).mpr (by simp)
  obtain ⟨C,hC⟩ := hd.lower
  have hu := hC A (by omega)
  rw [hz,zero_pow hd.pos.ne',mul_zero] at hu
  exact (Nat.pow_pos (show 0<A.card by omega)).not_ge hu

theorem PowerLaw.le (hd : PowerLaw T d) (hj : PowerLaw T j) : d ≤ j := by
  by_contra! hv
  obtain ⟨C,hC⟩ := hd.lower
  obtain ⟨B,hB⟩ := hj.upper
  let k := C^j*B^d+2
  have hk : 2≤k := by unfold k;omega
  obtain ⟨A,_,_,ha,he⟩ := hB k hk
  have hl := hC A (by omega)
  rw [ha] at hl
  have ht : k^((d-1)*j) ≤ (C^j*B^d)*k^((j-1)*d) := by
    calc
      _ = (k^(d-1))^j := by rw [pow_mul]
      _ ≤ (C*(excess A T)^d)^j := Nat.pow_le_pow_left hl _
      _ = C^j*((excess A T)^j)^d := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm d j]
      _ ≤ C^j*(B*k^(j-1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
      _ = _ := by rw [mul_pow,←mul_assoc,pow_mul]
  have hn : 0<j := hj.pos
  have hd' : (j-1)*d+1 ≤ (d-1)*j := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm j d]
    have hu : d ≤ d*j := Nat.le_mul_of_pos_right _ hn
    omega
  have hb := (Nat.pow_le_pow_right (by omega : 0<k) hd').trans ht
  rw [pow_succ'] at hb
  have he' := Nat.le_of_mul_le_mul_right hb (by positivity)
  unfold k at he'
  omega

theorem Law.unique (h : Law T d) (h' : Law T j) : d=j := by
  rcases h with ⟨rfl,h⟩|h <;> rcases h' with ⟨rfl,h'⟩|h'
  · rfl
  · exact (finite_not_power h h').elim
  · exact (finite_not_power h' h).elim
  exact le_antisymm (h.le h') (h'.le h)

theorem PowerLaw.examples (h : PowerLaw T d) :
    ∃ H : ℕ, ∀ n : ℕ, 2≤n →
      ∃ A : Finset ℂ, n ≤ A.card ∧ A.card ≤ (n+1)^H ∧
        n*excess A T ≤ (H+T.card^2)*A.card := by
  obtain ⟨C,hC⟩ := h.upper
  have hd := h.pos
  refine ⟨C+d,?_⟩
  intro n hn
  have hl := Nat.le_self_pow hd.ne' n
  obtain ⟨A,_,_,ha,he⟩ := hC (n^d) (by omega)
  have hv : excess A T ≤ C*n^(d-1) := by
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    rw [mul_pow,←pow_mul,mul_comm (d-1),pow_mul]
    exact he.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' _))
  refine ⟨A,by omega,?_,?_⟩
  · rw [ha]
    exact (Nat.pow_le_pow_left (by omega : n≤n+1) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ n*(C*n^(d-1)) := Nat.mul_le_mul_left _ hv
    _ = C*A.card := by rw [ha,mul_left_comm,←pow_succ',Nat.sub_add_cancel hd]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem Law.no_gap (h : Law T d) : ¬TemplateGap T := by
  rintro ⟨C,hC,hg⟩
  rcases h with ⟨_,h⟩|h
  · obtain ⟨m,hm,he⟩ := h.period
    obtain ⟨A,ha,hz⟩ := (he (m+1) (by omega)).mpr (by simp)
    have hu := hg A (by omega)
    rw [hz,Nat.cast_zero,mul_zero,zero_mul] at hu
    exact (Nat.cast_pos.mpr (by omega : 0<A.card)).not_ge hu
  obtain ⟨H,hH⟩ := h.examples
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max (2:ℝ) (C*((H:ℝ)+(T.card:ℝ)^2)*(2+2*(H:ℝ))))
  obtain ⟨hm,hu⟩ := max_lt_iff.mp hm
  have hl : 2<m := by exact_mod_cast hm
  have hn := Nat.le_self_pow (by decide : (2:ℕ)≠0) m
  obtain ⟨A,ha,hb,hv⟩ := hH (m^2) (by omega)
  exact (Inactive.small_product hC (by omega) hu ha hb hv).not_ge (hg A (by omega))

theorem law_of_algebraic (he : External T) (hp : Anchor T p)
    (hd : AlgebraicRank (family T p) d) : Law T d := by
  rcases hd.order with ⟨h,hz⟩|h
  · exact Or.inl ⟨h,to_finite he hp hz⟩
  exact Or.inr (to_power he hp h)

theorem algebraic_iff_law (he : External T) (hp : Anchor T p) :
    AlgebraicRank (family T p) d ↔ Law T d := by
  refine ⟨law_of_algebraic he hp,fun h => ?_⟩
  have ht : ¬Admissible T := fun hT => h.no_gap (fixed_template hT)
  obtain ⟨j,hj⟩ := classify (family_ex he hp ht)
  exact (Law.unique (law_of_algebraic he hp hj) h) ▸ hj

end Rank

end ComplexGap

end Directions.Critical
