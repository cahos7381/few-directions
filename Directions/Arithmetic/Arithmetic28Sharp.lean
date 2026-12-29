module

public import Directions.Arithmetic.Arithmetic28LogLog

/-!
# Sharp order of the degree obstruction

For n = (2^j)! the real cyclotomic field of degree φ(n)/2 supports an
n-point ellipse with n directions. A dyadic lower bound on the harmonic
sum proves the matching upper bound O(n / log log n) on this degree.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open Literal

namespace Arithmetic

open Polynomial in
/-- A real field of minimum possible degree supports a given order. -/
theorem least_trace_field {n : ℕ} (hn : 4≤n) :
    ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K),
      Admissible K n ∧ 2*Module.finrank ℚ K = n.totient := by
  let w := exp (2*Real.pi*I/n)
  have hn' : 0<n := by omega
  have hw : IsPrimitiveRoot w n := isPrimitiveRoot_exp n hn'.ne'
  have hu := roots_unit hn' ((mem_roots hn').mpr hw.pow_eq_one)
  have hi : w.im≠0 := by
    intro hi
    have hw' : conj w = w := Complex.ext (by simp) (by simp [hi])
    exact hw.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) (by omega)
      (by simpa only [sq,hw'] using unit_conj hu)
  let L := IntermediateField.adjoin ℚ ({w}:Set ℂ)
  let g := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let K := IntermediateField.comap g L
  let : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional ((hw.isIntegral hn').tower_top)
  let f : K →ₐ[ℚ] L := (g.comp K.val).codRestrict L.toSubalgebra fun a => a.2
  let : FiniteDimensional ℚ K := FiniteDimensional.of_injective f.toLinearMap f.injective
  have hmem : w ∈ L := IntermediateField.mem_adjoin_simple_self ℚ w
  have he : ((2*w.re:ℝ):ℂ) = w+w⁻¹ := by rw [Complex.inv_eq_conj hu,Complex.add_conj]
  have ht : ∃ t∈K, (t:ℂ)=w+w⁻¹ := by
    refine ⟨2*w.re,?_,he⟩
    change ((2*w.re:ℝ):ℂ) ∈ L
    rw [he]
    exact L.add_mem hmem (L.inv_mem hmem)
  refine ⟨K,inferInstance,⟨hn,w,hw,ht⟩,le_antisymm ?_ ?_⟩
  · let y : L := ⟨w,hmem⟩
    let F : K × K →ₗ[ℚ] L :=
      f.toLinearMap.comp (LinearMap.fst ℚ K K) +
        (LinearMap.mulRight ℚ y).comp (f.toLinearMap.comp (LinearMap.snd ℚ K K))
    have hf : Function.Injective F := by
      rintro ⟨a,b⟩ ⟨c,d⟩ hab
      have h' : ((a:ℝ):ℂ)+((b:ℝ):ℂ)*w = ((c:ℝ):ℂ)+((d:ℝ):ℂ)*w :=
        congrArg (fun x : L => (x:ℂ)) hab
      have hb : (b:ℝ)*w.im=(d:ℝ)*w.im := by
        simpa [Complex.mul_im] using congrArg Complex.im h'
      have hbd : b=d := Subtype.ext (mul_right_cancel₀ hi hb)
      subst d
      exact Prod.ext (Subtype.ext (Complex.ofReal_inj.mp (add_right_cancel h'))) rfl
    have hdeg : Module.finrank ℚ L=n.totient := by
      rw [←natDegree_cyclotomic n ℚ,cyclotomic_eq_minpoly_rat hw hn']
      exact IntermediateField.adjoin.finrank ((hw.isIntegral hn').tower_top)
    have hdim := LinearMap.finrank_le_finrank_of_injective hf
    rw [hdeg,Module.finrank_prod] at hdim
    omega
  exact Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
    (degree_dvd K hn' hw ht)

theorem regular_attain {K : IntermediateField ℚ ℝ} {n : ℕ} (hn : Admissible K n) :
    ∃ P, FieldSample K P n ∧ (slopes P).card=n := by
  have hh := hn.1
  obtain ⟨P,hp,hm⟩ := ordinary_attain hn (by omega : 0<n)
    (show Offset n n n from ⟨le_rfl,by rw [Nat.add_sub_cancel]⟩)
  have hc := hp.2.2.2.2
  have := Jet.lower hp.2.1 (by omega)
  exact ⟨P,hp,by rw [card_slopes];omega⟩

private theorem totient_scale (a b : ℕ) :
    (a*b).totient ≤ a*b.totient := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a≤1
    · interval_cases a <;> simp
    obtain ⟨p,hp,q,rfl⟩ := Nat.exists_prime_and_dvd (show a≠1 by omega)
    have hq := ih q (by nlinarith [hp.two_le])
    rw [mul_assoc,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left p hq)
    by_cases hd : p∣q*b
    · exact (Nat.totient_mul_of_dvd hd).le
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd)]
    exact Nat.mul_le_mul_right _ p.totient_le

private theorem harmonic_divisors (n : ℕ) :
    (n.totient:ℚ)*(∑ i∈n.divisors, (i:ℚ)⁻¹) ≤ n := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i∈n.divisors, ((n/i).totient:ℚ) := by
      apply sum_le_sum
      intro i hi
      have ht := totient_scale i (n/i)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi),mul_comm] at ht
      rw [←div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast Nat.pos_of_mem_divisors hi)]
      exact_mod_cast ht
    _ = _ := by rw [←Nat.cast_sum, Nat.sum_div_divisors n Nat.totient, Nat.sum_totient]

private theorem dyadic_lower (j : ℕ) :
    (j:ℚ)+2 ≤ 2*∑ i∈Ioc (0:ℕ) (2^j), (i:ℚ)⁻¹ := by
  induction j with
  | zero => norm_num [Nat.Ioc_succ_singleton]
  | succ j ih =>
    have hj := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j)
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hj]
    have hi : 1 ≤ 2*∑ i∈Ioc ((2:ℕ)^j) (2^(j+1)), (i:ℚ)⁻¹ := by
      calc
        _ = 2*∑ _i∈Ioc ((2:ℕ)^j) (2^(j+1)), ((2^(j+1):ℕ):ℚ)⁻¹ := by
          have hh : (2:ℕ)^(j+1)-2^j=2^j := by rw [pow_succ];omega
          rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,hh,←mul_assoc]
          push_cast
          rw [pow_succ,mul_comm (2:ℚ),mul_inv_cancel₀ (by positivity)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sum_le_sum fun i h => inv_anti₀ (by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp h).1) (by exact_mod_cast (mem_Ioc.mp h).2)
    push_cast
    linarith

theorem factorial_totient (j : ℕ) :
    (Nat.log 2 (Nat.log 2 (2^j).factorial)+4)*(2^j).factorial.totient ≤ 4*(2^j).factorial := by
  let n := (2^j).factorial
  have hdiv : Ioc (0:ℕ) (2^j) ⊆ n.divisors := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hi hi', (Nat.factorial_pos _).ne'⟩
  have hlo : (j:ℚ)+2 ≤ 2*∑ i∈n.divisors, (i:ℚ)⁻¹ := by
    apply (dyadic_lower j).trans
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hdiv fun _ _ _ => by positivity) (by norm_num)
  have hphi : (j+2)*n.totient ≤ 2*n := by
    have hrat : ((j:ℚ)+2)*n.totient ≤ 2*n := by
      linarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α:=ℚ) n.totient),
        harmonic_divisors n]
    exact_mod_cast hrat
  have hpow : n ≤ 2^(2^(2*j)) := by
    apply (Nat.factorial_le_pow _).trans
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hlog := Nat.log_mono_right (b:=2) (Nat.log_mono_right (b:=2) hpow)
  rw [Nat.log_pow (by decide),Nat.log_pow (by decide)] at hlog
  change (Nat.log 2 (Nat.log 2 n)+4)*n.totient ≤ 4*n
  calc
    _ ≤ (2*j+4)*n.totient := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((j+2)*n.totient) := by ring
    _ ≤ 2*(2*n) := Nat.mul_le_mul_left _ hphi
    _ = 4*n := by ring

end Arithmetic

open Arithmetic

/-- Unbounded sizes attain the double-logarithmic order of the degree bound. -/
theorem jamison_field_sharp (N : ℕ) :
    ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K) (P : Finset ℂ),
      N ≤ P.card ∧ (∀ z∈P, PointOver K z) ∧ NoThreeCollinear P ∧ OnEllipse P ∧
      (∀ z∈P, Vertex P z) ∧ (slopes P).card=P.card ∧
      2*Module.finrank ℚ K = P.card.totient ∧
      (Nat.log 2 (Nat.log 2 P.card)+4)*Module.finrank ℚ K ≤ 2*P.card := by
  let j := max N 4
  let n := (2^j).factorial
  have hsize : j≤n := Nat.lt_two_pow_self.le.trans (Nat.self_le_factorial _)
  obtain ⟨K,hk,ha,hd⟩ := least_trace_field (by omega : 4≤n)
  obtain ⟨P,⟨hp,hg,he,hv,hc⟩,hm⟩ := regular_attain ha
  refine ⟨K,hk,P,by omega,hp,no_three_iff.mpr hg,he,hv,by rw [hc];exact hm,
    by rw [hc];exact hd,?_⟩
  rw [hc]
  have hh := factorial_totient j
  change (Nat.log 2 (Nat.log 2 n)+4)*n.totient ≤ 4*n at hh
  rw [←hd,show ∀ a b : ℕ, a*(2*b)=2*(a*b) from fun _ _ => by ring] at hh
  omega

end Directions
