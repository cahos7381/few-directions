module

public import Addenda.Configurations.Bands28Near

/-!
# A uniform exponential gap outside the one-hole polygon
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

variable {q i j : ℕ}

set_option exponentiation.threshold 512 in
theorem choose_power (hi : i≤q) : (q.choose i)^64 ≤ 2^(448*i+q) := by
  have h : 2^(7*(q-i))*q.choose i ≤ (1+2^7)^q := by
    rw [add_pow,pow_mul]
    simp only [one_pow,Nat.one_mul,Nat.cast_id]
    exact (single_le_sum
      (f:=fun j => (2^7)^(q-j) * q.choose j)
      (fun _ _ => Nat.zero_le _) (show i∈range (q+1) from mem_range.mpr (by omega)))
  have he := Nat.pow_le_pow_left h 64
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm q 64,pow_mul (1+2^7 : ℕ) 64 q] at he
  have hc : ((1:ℕ)+2^7)^64≤2^449 := by decide
  have ht := he.trans (Nat.pow_le_pow_left hc q)
  rw [←pow_mul,show 449*q=7*(q-i)*64+(448*i+q) by omega,pow_add] at ht
  exact Nat.le_of_mul_le_mul_left ht (by positivity)

theorem two_holes_power (hq : 2*k<q) (hm : q≤2*k-1+4*(k/256)) :
    (q.choose (q-2*k))^2 * 2^(q/3) ≤ 2^(k-k/256) := by
  apply (Nat.pow_le_pow_iff_left (n:=32) (by decide)).mp
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
  refine (Nat.mul_le_mul_right _ (choose_power (Nat.sub_le q (2*k)))).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A rotation of a full polygon with one point removed. -/
def Punctured (T : Finset ℂ) (k : ℕ) :=
  ∃ a, ‖a‖=1 ∧ T=shift a (hole k (Phase.target k))

theorem to_hole (hk : 0<k) (ht : T.card+1=2*k) (hu : UnitSet T)
    (hd : T/T⊆roots (2*k)) : Punctured T k := by
  have hp : 0<2*k := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
  have hs := layer_ratio hp hd hx (unit_ne (hu _ hx))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(layer (2*k) x \ T).card by
    rw [card_sdiff_of_subset hs,card_layer hp (unit_ne (hu _ hx))];omega)
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hy' := layer_unit hp (hu _ hx) hy
  let d := Phase.target k
  have hd' := double_root hk (Phase.target_pow hk)
  have hv : ‖d‖=1 := roots_unit hp hd'
  let a := y/d
  have ha : ‖a‖=1 := by unfold a;rw [norm_div,hy',hv,div_one]
  have he : a*d=y := div_mul_cancel₀ _ (unit_ne hv)
  have hz : a^(2*k)=x^(2*k) := by
    unfold a
    rw [div_pow,(mem_layer hp (unit_ne (hu _ hx))).mp hy,
      (mem_roots hp).mp hd',div_one]
  refine ⟨a,ha,eq_of_subset_of_card_le ?_ (by
    rw [shift_size (unit_ne ha)];have := hole_size hk hd';omega)⟩
  intro z h
  have ha' := unit_ne ha
  refine mem_shift.mpr ⟨z/a,mem_erase.mpr ⟨?_,?_⟩,mul_div_cancel₀ _ ha'⟩
  · intro e
    have : a*d=z := by rw [←show z/a=d from e,mul_div_cancel₀ _ ha']
    exact hn ((this.symm.trans he) ▸ h)
  rw [mem_roots hp,div_pow,(mem_layer hp (unit_ne (hu _ hx))).mp (hs h),hz,
    div_self (pow_ne_zero _ (unit_ne (hu _ hx)))]

theorem no_fill (hk : 2≤k) (ht : T.card+1=2*k) (hu : UnitSet T)
    (hr : RigidChoice T) (hd : T/T⊆roots q) (hq : 0<q) : 2*k≤q := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
  have hn := unit_ne (hu _ hx)
  have hs := layer_ratio hq hd hx hn
  have hl := card_le_card hs
  rw [card_layer hq hn] at hl
  by_contra! h
  have he := eq_of_subset_of_card_le hs (by rw [card_layer hq hn];omega)
  have hm : roots q ⊆ {1} := by
    intro z hz
    refine mem_singleton.mpr (hr z ?_)
    rw [he]
    intro t ht
    rw [mem_layer hq hn,mul_pow,(mem_roots hq).mp hz,one_mul]
    exact (mem_layer hq hn).mp ht
  have := card_le_card hm
  rw [card_roots hq,card_singleton] at this
  omega

theorem exponential (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hk' : 2≤k) (hn : ¬Punctured T k) :
    (catalogue T).card ≤ (2*T.card)^2 * 2^(k-k/256) := by
  by_cases hs : SmallLoss T (k/256)
  · have hl : 4*(k/256)<T.card := by omega
    have hq := small_size ht hs hl
    have hd := small_roots ht hs hl
    have hp : 0<(T/T).card := by
      obtain ⟨z,hz⟩ := card_pos.mp (show 0<T.card by omega)
      exact card_pos.mpr ⟨_,div_mem_div hz hz⟩
    have hw := no_fill hk' hk.symm ht hr hd.subset hp
    have hq' : 2*k<(T/T).card := lt_of_le_of_ne hw (by
      intro he
      exact hn (to_hole (by omega) hk.symm ht (hd.trans (congrArg roots he.symm)).subset))
    exact (near ht hk hq' hd.subset).trans (Nat.mul_le_mul
      (Nat.le_self_pow (by decide) _) (two_holes_power hq' (by omega)))
  exact far ht hr hk hs

end Bands
end Directions
