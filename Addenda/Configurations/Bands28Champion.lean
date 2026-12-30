module

public import Addenda.Configurations.Bands28Exponent

/-!
# The one-hole support uniquely maximizes the number of critical square roots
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

theorem many_words (hk : 0<k) :
    2^k≤(primitiveWords k).card+k*2^(k/2) := by
  let D := k.divisors.erase 1
  let f := fun r => (roots k).powerset.filter fun X => Periodic X r
  have hs : (roots k).powerset⊆primitiveWords k ∪ D.biUnion f := by
    intro X hx
    obtain ⟨r,hr,ho,hf⟩ := period_order hk (mem_powerset.mp hx)
    by_cases he : r=1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ho.mpr he⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨he,hr⟩,
      mem_filter.mpr ⟨hx,(hf r hr).mpr (dvd_refl r)⟩⟩)
  have hc := card_le_card hs
  rw [card_powerset,card_roots hk] at hc
  refine hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  have hd : D.card≤k := (card_le_card (erase_subset ..)).trans (Nat.card_divisors_le_self _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro e he
  obtain ⟨he,hv⟩ := mem_erase.mp he
  have := Nat.pos_of_mem_divisors hv
  unfold f
  rw [fixed_count hk hv]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega) (by decide : 0<2))

theorem Solution.scale (s : Solution X T) (ha : ‖a‖=1) :
    Solution (shift a X) (shift (a^2) T) := by
  refine ⟨unit_shift ha s.unit,by rw [shift_product,s.labels],?_⟩
  rw [shift_size (unit_ne ha),shift_size (pow_ne_zero _ (unit_ne ha)),s.width]

theorem catalogue_rotation (ht : UnitSet T) (ho : Odd T.card) (ha : ‖a‖=1) :
    (catalogue (shift a T)).card=(catalogue T).card := by
  have hu := unit_shift ha ht
  have hv : Odd (shift a T).card := by rwa [shift_size (unit_ne ha)]
  obtain ⟨b,hb,rfl⟩ := square_root ha
  have hn := unit_ne hb
  have hi : ‖b⁻¹‖=1 := by rw [norm_inv,hb,inv_one]
  symm
  apply card_bij' (fun S _ => shift b S) (fun S _ => shift b⁻¹ S)
  · intro S hs
    exact (in_catalogue hu hv).mpr (((in_catalogue ht ho).mp hs).scale hb)
  · intro S hs
    have h := ((in_catalogue hu hv).mp hs).scale hi
    rw [shift_comp,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),shift_one] at h
    exact (in_catalogue ht ho).mpr h
  · intro S _
    rw [shift_comp,inv_mul_cancel₀ hn,shift_one]
  intro S _
  rw [shift_comp,mul_inv_cancel₀ hn,shift_one]

theorem Punctured.card (s : Punctured T k) (hk : 0<k) :
    (catalogue T).card=(primitiveWords k).card := by
  obtain ⟨a,ha,rfl⟩ := s
  rw [catalogue_rotation (hole_unit hk _) (hole_odd hk (double_root hk (Phase.target_pow hk))) ha,
      decoded_count hk (Phase.target_pow hk)]

theorem prefactor_aux (hj : 64≤n) : (2048*(n+1))^2≤2^n := by
  induction n, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    nlinarith

theorem prefactor (hk : 32768≤k) : (4*k)^2≤2^(k/512) :=
  (Nat.pow_le_pow_left (by omega : 4*k≤2048*(k/512+1)) _).trans (prefactor_aux (by omega))

theorem scarce (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hk' : 32768≤k) (hn : ¬Punctured T k) :
    (catalogue T).card ≤ 2^(k-k/512) := by
  apply (exponential ht hr hk (by omega) hn).trans
  have he := (Nat.pow_le_pow_left (by omega : 2*T.card≤4*k) _).trans (prefactor hk')
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem plenty (hk : 32768≤k) : 2^(k-1)≤(primitiveWords k).card := by
  have h : k≤2^(k/512) := (show k ≤ 4*k by omega).trans
    ((Nat.le_self_pow (by decide) _).trans (prefactor hk))
  have he : k*2^(k/2)≤2^(k-1) := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv := many_words (show 0<k by omega)
  rw [show (2:ℕ)^k=2^(k-1)*2 by rw [←pow_succ, Nat.sub_add_cancel (by omega)]] at hv
  omega

/-- Sharp upper bound, with the complete equality condition. -/
theorem champion (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hk' : 32768≤k) :
    let M := (∑ e∈k.divisors, moebius e * 2^(k/e)).toNat
    (catalogue T).card≤M ∧ ((catalogue T).card=M ↔ Punctured T k) := by
  have hp : 0<k := by omega
  dsimp only
  rw [word_count hp,Int.toNat_natCast]
  by_cases hs : Punctured T k
  · rw [hs.card hp]
    exact ⟨le_rfl,iff_of_true rfl hs⟩
  have he := ((scarce ht hr hk hk' hs).trans_lt
    ((Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k-k/512<k-1)).trans_le (plenty hk')))
  exact ⟨he.le,iff_of_false he.ne hs⟩

end Bands
end Directions
