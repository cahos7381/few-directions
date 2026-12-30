/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixBase

/-!
# Fourier coefficients at a prime coprime to the base conductor
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {p n i j k : ℕ} {r : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem powers_fixed (hp : p.Prime) (hn : 0<n) (hc : p.Coprime n)
    (hk : 0<k) (hkp : k<p) :
    ∃ τ : ℂ ≃+* ℂ, (∀ z : ℂ,z^p=1 → τ z=z^k) ∧ (∀ z∈cyc n,τ z=z) := by
  have h := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)).symm
  obtain ⟨τ,ht,hf⟩ := joint hp.pos hn hc h (Nat.coprime_one_left _)
  refine ⟨τ,ht,fun z hz => fixed hz τ ?_⟩
  exact (hf _ (Apex.edge_root hn).pow_eq_one).trans (pow_one _)

theorem wave_map (hp : p.Prime) (hn : 0<n) (hc : p.Coprime n)
    (hr : r^p=1) {u : ℕ → ℂ} (hf : ∀ j<p,u j∈cyc n) (hk : 0<k) (hkp : k<p) :
    ∃ τ : ℂ ≃+* ℂ, τ r=r^k ∧ wave p r u k=τ (∑ j∈range p,r^j*u j) := by
  obtain ⟨τ,ht,he⟩ := powers_fixed hp hn hc hk hkp
  refine ⟨τ,ht _ hr,?_⟩
  rw [wave,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_mul,map_pow,ht _ hr,he _ (hf _ (mem_range.mp hj)),←pow_mul,←pow_mul,mul_comm j k]

theorem unique_relation (hp : p.Prime) (hn : 0<n) (hc : p.Coprime n)
    (hr : IsPrimitiveRoot r p) {u : ℕ → ℂ} (hf : ∀ j<p,u j∈cyc n)
    (he : ∑ j∈range p,r^j*u j=0) (hi : i<p) (hj : j<p) : u i=u j := by
  have hz (k) (h : k∈range p) (h' : k≠0) : wave p r u k=0 := by
    obtain ⟨τ,_,ht⟩ := wave_map hp hn hc hr.pow_eq_one hf (Nat.pos_of_ne_zero h') (mem_range.mp h)
    rw [ht,he,map_zero]
  apply mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero)
  rw [←recover hp.pos hr u hi,←recover hp.pos hr u hj]
  apply sum_congr rfl
  intro k hk
  by_cases e : k=0
  · rw [e,pow_zero,pow_zero]
  rw [hz k hk e,mul_zero,mul_zero]

theorem Digits.symmetric (d : Digits T X p n r) (hp : p.Prime) (hn : 0<n)
    (hc : p.Coprime n) (hr : IsPrimitiveRoot r p) (hx : ∀ i∈T,(X i)^(p*n)=1)
    {σ : ℂ ≃+* ℂ} (hσ : Inverts σ p n) (hs : σ (∑ i∈T,X i)=∑ i∈T,X i)
    (hi : i<p) (hj : j<p) (he : i+j=p) : d.sums i=d.sums j := by
  have hf (k : ℕ) : σ (d.sums k)=d.sums k :=
    fixed (d.inside hn k) σ (hσ.fixed _ (Apex.edge_root hn).pow_eq_one)
  have hw (k) (hk : k∈range p) : σ (wave p r d.sums k)=wave p r d.sums k := by
    by_cases h : k=0
    · subst k
      simp only [wave,pow_zero,one_mul,map_sum,hf]
    obtain ⟨τ,_,ha⟩ := wave_map hp hn hc hr.pow_eq_one (u:=d.sums) (fun t _ => d.inside hn t)
      (Nat.pos_of_ne_zero h) (mem_range.mp hk)
    rw [ha,←d.sum_eq,commute (mul_pos hp.pos hn) (within (mul_pos hp.pos hn) hx),hs]
  have hr' : σ ((r^i)⁻¹)=(r^j)⁻¹ := by
    rw [map_inv₀,map_pow,hσ.invert _ hr.pow_eq_one,inv_pow]
    apply congrArg Inv.inv
    apply mul_left_cancel₀ (pow_ne_zero i (hr.ne_zero hp.ne_zero))
    rw [mul_inv_cancel₀ (pow_ne_zero i (hr.ne_zero hp.ne_zero)),←pow_add,he,hr.pow_eq_one]
  apply mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero)
  have h := congrArg σ (recover hp.pos hr d.sums hi)
  rw [map_sum,map_mul,map_natCast,hf] at h
  rw [←h,←recover hp.pos hr d.sums hj]
  exact sum_congr rfl fun k hk => by rw [map_mul,map_pow,hr',hw k hk]

structure Layer (T : Finset ι) (X : ι → ℂ) (p n : ℕ) (r : ℂ) extends Digits T X p n r where
  bad : Bad T X (p*n) r
  prime : p.Prime
  pos : 0<n
  co : p.Coprime n
  phase : IsPrimitiveRoot r p
  mirror : ∀ i j, i<p → j<p → i+j=p → toDigits.sums i=toDigits.sums j

theorem Bad.layer (b : Bad T X k r) :
    ∃ p n : ℕ, ∃ U : Finset ι, ∃ Y : ι → ℂ, Nonempty (Layer U Y p n r) := by
  obtain ⟨p,n,hp,_,ho,hc,hr,U,Z,b'⟩ := b.base
  have hn : 0<n := by obtain ⟨a,ha⟩ := ho;omega
  obtain ⟨σ,hσ⟩ := inverting hp hn hc
  obtain ⟨Y,hY,hf⟩ := b'.invariant hp hc hr hσ
  obtain ⟨d⟩ := group_exists hp.pos hn (hr.pow_of_coprime n hc.symm) hY.roots
  exact ⟨p,n,U,Y,⟨d,hY,hp,hn,hc,hr,fun _ _ => d.symmetric hp hn hc hr hY.roots hσ hf⟩⟩

end Six
end Fu

end Directions.BandGap.Lift
