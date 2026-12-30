module

public import Addenda.Configurations.Bands28Period

/-!
# Möbius inversion for a binary choice on the k-th roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

open ArithmeticFunction

theorem down_roots (hh : 0<h) (hk : 0<k) :
    roots h⊆roots k ↔ h∣k := by
  constructor
  · intro hs
    have hw := isPrimitiveRoot_exp h hh.ne'
    exact hw.dvd_of_pow_eq_one k ((mem_roots hk).mp (hs ((mem_roots hh).mpr hw.pow_eq_one)))
  rintro ⟨r,rfl⟩ z hz
  rw [mem_roots hk,pow_mul,(mem_roots hh).mp hz,one_pow]

theorem period_order (hk : 0<k) (hs : X⊆roots k) :
    ∃ r∈k.divisors, (PeriodOne k X ↔ r=1) ∧
      ∀ h∈k.divisors, Periodic X h ↔ h∣r := by
  have hl : ∃ r>0, r∣k ∧ ∀ c∈roots k, (∀ x∈X, c*x∈X) ↔ c∈roots r := by
    by_cases he : X.Nonempty
    · obtain ⟨A,rfl⟩ := exists_lift (fun _ hx => roots_unit hk (hs hx))
      have ha : A.Nonempty := card_pos.mp (by simpa only [card_coords] using card_pos.mpr he)
      have hr := card_mulStabilizer_pos ha
      have hp := full_order ha
      have hd : roots A.mulStabilizer.card⊆roots k := by
        obtain ⟨x,hx⟩ := he
        intro c hc
        have hz := mul_mem_roots hk (hs ((hp c).mpr hc _ hx)) (inv_mem_roots hk (hs hx))
        rwa [mul_assoc,mul_inv_cancel₀ (unit_ne (roots_unit hk (hs hx))),mul_one] at hz
      exact ⟨_,hr,(down_roots hr hk).mp hd,fun c _ => hp c⟩
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨k,hk,dvd_refl _,fun _ hc => iff_of_true (by simp) hc⟩
  obtain ⟨r,hr,hd,hp⟩ := hl
  refine ⟨r,Nat.mem_divisors.mpr ⟨hd,hk.ne'⟩,?_,?_⟩
  · constructor
    · intro h
      have hi : roots r⊆{1} := fun c hc =>
        have hk' := (down_roots hr hk).mpr hd hc
        mem_singleton.mpr (h c hk' ((hp c hk').mpr hc))
      have := card_le_card hi
      rw [card_roots hr,card_singleton] at this
      omega
    rintro rfl c hc he
    simpa only [pow_one] using (mem_roots hr).mp ((hp c hc).mp he)
  intro h hh
  have hh' := Nat.pos_of_mem_divisors hh
  rw [←down_roots hh' hr]
  have hs' := (down_roots hh' hk).mpr (Nat.mem_divisors.mp hh).1
  exact ⟨fun h c hc => (hp c (hs' hc)).mp (h c hc),fun h c hc =>
    (hp c (hs' hc)).mpr (h hc)⟩

theorem fixed_eq (hh : 0<h) (hk : 0<k) :
    (roots (h*k)).powerset.filter (fun X => Periodic X h) =
    (roots k).powerset.image (Phase.lift h) := by
  have hp := Nat.mul_pos hh hk
  ext X
  rw [mem_filter,mem_powerset,mem_image]
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨X.image (·^h),mem_powerset.mpr ?_,
      ht.fill hh (fun _ hx => roots_unit hp (hs hx))⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_roots hk,←pow_mul]
    exact (mem_roots hp).mp (hs hx)
  rintro ⟨A,hA,rfl⟩
  refine ⟨?_,lift_period hh A⟩
  intro x hx
  rw [mem_roots hp,pow_mul]
  exact (mem_roots hk).mp (mem_powerset.mp hA ((mem_lift hh).mp hx))

theorem fixed_count (hk : 0<k) (hd : h∈k.divisors) :
    ((roots k).powerset.filter (fun X => Periodic X h)).card=2^(k/h) := by
  have hh := Nat.pos_of_mem_divisors hd
  have hv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hp : 0<k/h := by by_contra! e; rw [Nat.eq_zero_of_le_zero e,mul_zero] at hv;omega
  have hs := fixed_eq hh hp
  rw [hv] at hs
  rw [hs,card_image_of_injOn,card_powerset,card_roots hp]
  exact fun _ hx _ hy => lift_injective hh (fun _ hx' => roots_unit hp (mem_powerset.mp hx hx'))
    (fun _ hy' => roots_unit hp (mem_powerset.mp hy hy'))

theorem selector (hk : 0<k) (hs : X⊆roots k) :
    (∑ e ∈ k.divisors, if Periodic X e then moebius e else 0) =
      if PeriodOne k X then 1 else 0 := by
  obtain ⟨r,hr,ho,hf⟩ := period_order hk hs
  have he : k.divisors.filter (Periodic X) = r.divisors := by
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨he,h⟩
      exact Nat.mem_divisors.mpr ⟨(hf _ he).mp h,(Nat.pos_of_mem_divisors hr).ne'⟩
    intro he
    have hh := (Nat.mem_divisors.mp he).1
    have hm := Nat.mem_divisors.mpr ⟨hh.trans (Nat.mem_divisors.mp hr).1,hk.ne'⟩
    exact ⟨hm,(hf _ hm).mpr hh⟩
  rw [←sum_filter,he,←coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply,ho]
  split <;> simp_all

theorem word_count (hk : 0<k) :
    (∑ e∈k.divisors, moebius e * 2^(k/e)) = ((primitiveWords k).card : ℤ) := by
  have aux (e : ℕ) (he : e∈k.divisors) :
      moebius e * 2^(k/e) =
      ∑ X∈(roots k).powerset, if Periodic X e then moebius e else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,fixed_count hk he]
    push_cast
    rw [mul_comm]
  rw [sum_congr rfl aux,sum_comm,primitiveWords,←sum_boole]
  exact sum_congr rfl fun X hx => selector hk (mem_powerset.mp hx)

/-- Exact number of solutions in the one-omission case. -/
theorem hole_count (hk : 0<k) (hd : d^k=-1) :
    ((catalogue (hole k d)).card : ℤ)=∑ e∈k.divisors, moebius e * 2^(k/e) := by
  rw [decoded_count hk hd,word_count hk]

end Bands
end Directions
