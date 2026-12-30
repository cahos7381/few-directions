module

public import Addenda.Counting.Critical28Factor

/-!
# Recognition and counting by one chain of finite queries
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


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

/-- The sites form a quadratic list in the input cardinality. -/
def sites (T : Finset ℂ) : Finset (ℕ × ℂ) :=
  ((range (half T)).biUnion fun h => (proj h T).image (fun z => (h,z))).filter
    (fun p => Node T p.1 p.2)

theorem sites_bound (T : Finset ℂ) : (sites T).card≤half T*T.card := by
  refine (card_filter_le ..).trans (card_biUnion_le.trans ?_)
  have hs : ∑ _h∈range (half T), T.card=half T*T.card := by
    rw [sum_const,card_range,smul_eq_mul]
  rw [←hs]
  exact sum_le_sum fun _ _ => card_image_le.trans card_image_le

theorem sites_in (s : Node T h z) (ht : UnitSet T) : (h,z)∈sites T :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr (s.drop ht).1,
    mem_image.mpr ⟨_,s.key,rfl⟩⟩,s⟩

theorem narrow_test (ht : UnitSet T) (hw : 2*k=T.card+1) :
    Narrow T k ↔ Punctured T k := by
  have hp : 0<k := by omega
  refine ⟨to_hole hp hw.symm ht,?_⟩
  rintro ⟨a,ha,rfl⟩ z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_shift.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_shift.mp hy
  rw [mul_div_mul_left _ _ (unit_ne ha)]
  exact div_root (by omega) (mem_erase.mp hu).2 (mem_erase.mp hv).2

theorem wide_rank (ht : UnitSet T) (hw : 2*k=T.card+1) (hn : ¬Narrow T k) :
    2≤k := by
  by_contra! h
  apply hn
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  have he := card_le_one_iff.mp (by omega : T.card≤1) hx hy
  rw [he,div_self (unit_ne (ht _ hy)),mem_roots (by omega : 0<2*k),one_pow]

def primitiveCount (k : ℕ) : ℕ :=
  (∑ e∈k.divisors,ArithmeticFunction.moebius e*2^(k/e)).toNat

theorem primitive_eq (hk : 0<k) : primitiveCount k=(primitiveWords k).card := by
  rw [primitiveCount,word_count hk,Int.toNat_natCast]

/-- Finite equality tests on the circle, with an arbitrary admissible
site at each nonterminal step. No list of square roots is formed. -/
def scan : ℕ → Finset ℂ → ℕ
  | 0, _ => 0
  | m+1, T =>
    if Narrow T (half T) then primitiveCount (half T)
    else if LongTest T (half T) then 2
    else if hs : (sites T).Nonempty then
      let p := hs.choose
      scan m (slice p.1 T p.2) * factor T p.1 p.2
    else 0

theorem scan_correct (ht : UnitSet T) (hr : RigidChoice T)
    (ho : Odd T.card) (hm : T.card<3^m) : scan m T=(catalogue T).card := by
  induction m generalizing T with
  | zero =>
    rw [pow_zero] at hm
    obtain ⟨r,hr⟩ := ho
    omega
  | succ m ih =>
    have hw : 2*half T=T.card+1 := by unfold half;obtain ⟨r,h⟩ := ho;omega
    rw [scan]
    split
    next h => rw [primitive_eq (by omega),((narrow_test ht hw).mp h).card (by omega)]
    next h =>
      have hk := wide_rank ht hw h
      split
      next hl => exact (hl.count ht hr hw hk).symm
      next hl =>
        split
        next hs =>
          let p := hs.choose
          have hg : Node T p.1 p.2 := (mem_filter.mp hs.choose_spec).2
          have hp := (hg.drop ht).2
          rw [pow_succ] at hm
          change scan m (slice p.1 T p.2)*factor T p.1 p.2=_
          rw [hg.exact_count ht hr ho,ih (slice_unit ht _ _) (hg.rigid ht hr)
            hg.odd_slice (by omega)]
        next hs =>
          symm
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro A hA
          have f := (in_catalogue ht ho).mp hA
          have ha : A.card=half T := by have := f.width;omega
          obtain ⟨j,z,hz⟩ := detect f hr (by omega) (by rwa [ha,←narrow_test ht hw]) (by rwa [ha])
          exact hs ⟨_,sites_in hz ht⟩

def count (T : Finset ℂ) : ℕ := scan (Nat.log 3 T.card+1) T

theorem count_correct (ht : UnitSet T) (hr : RigidChoice T) (ho : Odd T.card) :
    count T=(catalogue T).card :=
  scan_correct ht hr ho (Nat.lt_pow_succ_log_self (by decide : 1<3) _)

end Critical

end Bands
end Directions
