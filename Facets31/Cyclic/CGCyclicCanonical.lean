/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.CGCyclicDomain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Uniqueness of the orbit representatives for the endpoint ratio. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

variable {T : Finset Point} {p z : Point} {N : ℕ} {q t u : ℂ} {a b : ℤ}

theorem zpow_mem_heightGroup (hq : q∈heightGroup T) (m : ℤ) : q^m∈heightGroup T := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact (heightGroup T).pow_mem hq n
  | negSucc n =>
    rw [zpow_negSucc]
    exact heightGroup_inv ((heightGroup T).pow_mem hq _)

theorem inj_powers (hne : q≠0) (hi : Infinite q) (he : q^a=q^b) : a=b := by
  have aux {i j : ℤ} (hl : i<j) (h : q^i=q^j) : False := by
    apply hi (j-i).toNat (by omega)
    rw [←zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ hne,←h,
      div_self (zpow_ne_zero _ hne)]
  rcases lt_trichotomy a b with h | h | h
  · exact (aux h he).elim
  · exact h
  exact (aux h he.symm).elim

theorem domain_unique (hn : 0<N) (hne : q≠0) (hi : Infinite q)
    (ht : t∈domain T q N) (hu : u∈domain T q N) (he : q^a*t=q^b*u) :
    a=b ∧ t=u := by
  obtain ⟨_,i,hil,hix⟩ := (mem_domain hn).mp ht
  obtain ⟨_,j,hjl,hjx⟩ := (mem_domain hn).mp hu
  have h := congrArg (fun y => y^N) he
  rw [mul_pow,mul_pow,hix,hjx,←zpow_natCast (q^a),←zpow_natCast (q^b),
    ←zpow_mul,←zpow_mul,←zpow_natCast q i,←zpow_natCast q j,
    ←zpow_add₀ hne,←zpow_add₀ hne] at h
  have h' := congrArg (fun i : ℤ => i/(N:ℤ)) (inj_powers hne hi h)
  have hn' : (N:ℤ)≠0 := by omega
  rw [add_comm (a*_),(Int.add_mul_ediv_right _ _ hn'),
    add_comm (b*_),Int.add_mul_ediv_right _ _ hn',
    Int.ediv_eq_zero_of_lt (by omega) (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,zero_add] at h'
  rw [h'] at he
  exact ⟨h',mul_left_cancel₀ (zpow_ne_zero _ hne) he⟩

theorem Band.powers (B : Band T p z N) (ht : t∈heightGroup T) :
    ∃ a : ℤ, t^N=(p.2/z.2)^a := by
  have hq := div_ne_zero (B.external p B.first) (B.external z B.last)
  induction ht using Submonoid.closure_induction with
  | mem v hv =>
    obtain ⟨w,hw,y,hy,rfl⟩ := hv
    obtain ⟨i,_,hi⟩ := B.weights w hw
    obtain ⟨j,_,hj⟩ := B.weights y hy
    refine ⟨(j:ℤ)-i,?_⟩
    rw [←div_div_div_cancel_left₀ _ _ (B.external p B.first),div_pow,hj,hi,
      zpow_sub₀ hq,zpow_natCast,zpow_natCast]
  | one => exact ⟨0,by rw [one_pow,zpow_zero]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [mul_pow,ha,hb,zpow_add₀ hq]⟩

theorem Band.decompose (B : Band T p z N) (ht : t∈heightGroup T) :
    ∃! e : ℤ × ℂ, e.2∈domain T (p.2/z.2) N ∧ t=(p.2/z.2)^e.1*e.2 := by
  let q := p.2/z.2
  have he : q≠0 := div_ne_zero (B.external p B.first) (B.external z B.last)
  have hn : 0<(N:ℤ) := by exact_mod_cast B.pos
  obtain ⟨m,hm⟩ := B.powers ht
  let k := m/(N:ℤ)
  let j := m%(N:ℤ)
  let u := t/q^k
  have hj : 0≤j := Int.emod_nonneg _ hn.ne'
  have hl : j<N := Int.emod_lt_of_pos _ hn
  have hq := zpow_mem_heightGroup (ratio_mem_heightGroup B.first B.last) k
  have hu : u∈domain T q N := by
    refine (mem_domain B.pos).mpr ⟨?_,j.toNat,by omega,?_⟩
    · unfold u
      rw [div_eq_mul_inv]
      exact (heightGroup T).mul_mem ht (heightGroup_inv hq)
    unfold u
    rw [div_pow,hm,←zpow_natCast (q^k),←zpow_mul,←zpow_natCast q j.toNat,
      Int.toNat_of_nonneg hj]
    change q^m / q^(k*(N:ℤ)) = q^j
    rw [div_eq_iff (zpow_ne_zero _ he),←zpow_add₀ he]
    exact congrArg (fun i : ℤ => q^i) (Int.emod_add_ediv_mul m N).symm
  have htu : t=q^k*u := (mul_div_cancel₀ _ (zpow_ne_zero _ he)).symm
  refine ⟨(k,u),⟨hu,htu⟩,?_⟩
  rintro ⟨l,w⟩ ⟨hw,h⟩
  have h' := domain_unique B.pos he B.infinite hw hu (h.symm.trans htu)
  exact Prod.ext h'.1 h'.2

end Cyclic

end ComplexGap

end Directions.Critical
