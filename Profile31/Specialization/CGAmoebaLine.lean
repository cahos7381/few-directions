/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaLeaf

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A rigid graph forces the support onto one rational line. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ} {P : Form d} {L : Leaf q u P}

theorem distinct_support (h : Principal q u P) (hq : ∀ i,q i≠0) (hu : u≠0) :
    ∃ m∈P.support, ∃ l∈P.support, m≠l := by
  obtain ⟨m,hm⟩ := support_nonempty h
  by_contra! hs
  have he : P.support={m} := by
    ext l
    rw [mem_singleton]
    exact ⟨fun hl => hs l hl m hm,fun h => h.symm ▸ hm⟩
  have hz : MvPolynomial.aeval (pt q u) P=0 := h.root
  rw [eval_sum,he,sum_singleton] at hz
  exact term_ne (pt_ne hq hu) hm hz

def Distinct (P : Form d) : Prop :=
  Set.InjOn (fun m : Index d => m none) ↑P.support

theorem distinct (h : Principal q u P) (hr : L.Rigid) : Distinct P := by
  intro m hm l hl he
  change m none=l none at he
  apply Finsupp.ext
  rintro (_ | i)
  · exact he
  obtain ⟨c,hc⟩ := L.rule h hr i
  have hv := hc m hm l hl
  rw [he,add_right_inj] at hv
  exact Nat.cast_injective (R:=ℂ) hv

theorem pair (h : Principal q u P) (hq : ∀ i,q i≠0) (hu : u≠0) (hd : Distinct P) :
    ∃ m∈P.support, ∃ l∈P.support, l none<m none := by
  obtain ⟨m,hm,l,hl,hne⟩ := distinct_support h hq hu
  rcases lt_or_gt_of_ne (show m none≠l none from fun he => hne (hd hm hl he)) with hv | hv
  · exact ⟨l,hl,m,hm,hv⟩
  exact ⟨m,hm,l,hl,hv⟩

theorem support_line (h : Principal q u P) (hq : ∀ i,q i≠0) (hu : u≠0) (hr : L.Rigid) :
    ∃ (a : ℕ) (b c : Fin d → ℤ), 0<a ∧
      ∀ m∈P.support, ∀ i, (a:ℤ)*m (some i)=b i*(m none:ℤ)+c i := by
  obtain ⟨m,hm,l,hl,he⟩ := pair h hq hu (distinct h hr)
  let a := m none-l none
  let b := fun i => (m (some i):ℤ)-l (some i)
  let c := fun i => (a:ℤ)*l (some i)-b i*l none
  refine ⟨a,b,c,by unfold a;omega,?_⟩
  intro p hp i
  obtain ⟨x,hx⟩ := L.rule h hr i
  apply Int.cast_injective (α:=ℂ)
  unfold c b a
  rw [Nat.cast_sub he.le]
  push_cast
  linear_combination
    ((m none:ℂ)-l none) * (hx p hp l hl) - ((p none:ℂ)-l none) * (hx m hm l hl)

theorem algebraic_sum {t : ℂ} (h : Principal q u P) (hd : Distinct P)
    (hz : ∑ m∈P.support, (P.coeff m:ℂ)*t^(m none)=0) : IsAlgebraic ℚ t := by
  let Q := ∑ m∈P.support, Polynomial.monomial (m none) (P.coeff m)
  refine ⟨Q,?_,?_⟩
  · obtain ⟨m,hm⟩ := support_nonempty h
    intro he
    have hv := congrArg (Polynomial.lcoeff ℚ (m none)) he
    unfold Q at hv
    rw [map_sum,map_zero,sum_eq_single_of_mem _ hm,Polynomial.lcoeff_apply,
      Polynomial.coeff_monomial_same] at hv
    · exact MvPolynomial.mem_support_iff.mp hm hv
    intro l hl hn
    exact Polynomial.coeff_monomial_of_ne _ (fun hh => hn ((hd hm hl hh).symm))
  unfold Q
  rw [map_sum]
  simpa [Polynomial.aeval_monomial] using hz

theorem line_algebraic (h : Principal q u P) (hq : ∀ i,q i≠0) (hu : u≠0) (hr : L.Rigid) :
    ∃ a : ℤ, a≠0 ∧ ∃ b : Fin d → ℤ, IsAlgebraic ℚ (u^a * ∏ i,(q i)^(b i)) := by
  obtain ⟨a,b,c,ha,hline⟩ := support_line h hq hu hr
  choose r he using fun i => IsAlgClosed.exists_pow_nat_eq (q i) ha
  have hn : ∀ i, r i≠0 := by
    intro i hi
    apply hq i
    rw [←he i,hi,zero_pow ha.ne']
  let t := u * ∏ i, (r i)^(b i)
  let C := ∏ i, (r i)^(c i)
  have hC : C≠0 := prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hn i))
  have hprod (m : Index d) (hm : m∈P.support) :
      term P (pt q u) m = (P.coeff m:ℂ)*t^(m none)*C := by
    have hi (i : Fin d) : q i^(m (some i)) = ((r i)^(b i))^(m none) * (r i)^(c i) := by
      rw [←he i,←pow_mul,←zpow_natCast, Nat.cast_mul,hline m hm i,
        zpow_add₀ (hn i),zpow_mul,zpow_natCast]
    simp only [term,Fintype.prod_option,pt_none,pt_some,hi,prod_mul_distrib,prod_pow,t,C,mul_pow,mul_assoc]
  have hz : MvPolynomial.aeval (pt q u) P=0 := h.root
  rw [eval_sum] at hz
  have ht : IsAlgebraic ℚ t := by
    apply algebraic_sum h (distinct h hr)
    apply (mul_eq_zero.mp (show (∑ m∈P.support,(P.coeff m:ℂ)*t^(m none))*C=0 by
      rw [sum_mul]
      exact (sum_congr rfl (fun m hm => (hprod _ hm).symm)).trans hz)).resolve_right hC
  refine ⟨a,by exact_mod_cast ha.ne',b,?_⟩
  have he' : t^a = u^(a:ℤ) * ∏ i, q i^(b i) := by
    unfold t
    rw [mul_pow,zpow_natCast,←prod_pow]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [←he i,←zpow_natCast,←zpow_natCast (r i),←zpow_mul,←zpow_mul,mul_comm (b i)]
  rw [←he']
  exact ht.pow _

end Amoeba

end ComplexGap

end Directions.Critical
