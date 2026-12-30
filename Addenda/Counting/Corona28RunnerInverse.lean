module

public import Addenda.Counting.Corona28Runner

/-!
# Transversals of the inverse pairs in an odd polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b z x y : ℂ}


/-- A choice of one of each pair of inverse complex numbers. -/
structure Orientation (U C : Finset ℂ) : Prop where
  sub : C⊆U
  toggle : ∀ y∈U, y⁻¹∈C ↔ y∉C

def orientations (U : Finset ℂ) := U.powerset.filter (Orientation U)

theorem mem_orientations : C∈orientations U ↔ Orientation U C :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩

theorem inverse_iff : x∈X⁻¹ ↔ x⁻¹∈X := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp h
    simpa
  exact fun h => mem_inv.mpr ⟨_,h,inv_inv _⟩

theorem Orientation.partition (s : Orientation U C) (hi : ∀ x∈U, x⁻¹∈U) :
    C∪C⁻¹=U ∧ Disjoint C C⁻¹ := by
  constructor
  · ext x
    rw [mem_union,inverse_iff]
    constructor
    · rintro (hx|hx)
      · exact s.sub hx
      simpa using hi _ (s.sub hx)
    intro hx
    rw [s.toggle _ hx]
    exact em _
  exact disjoint_left.mpr fun x hx h => ((s.toggle x (s.sub hx)).mp (inverse_iff.mp h)) hx

theorem Orientation.size (s : Orientation U C) (hi : ∀ x∈U, x⁻¹∈U) : 2*C.card=U.card := by
  obtain ⟨h,h'⟩ := s.partition hi
  rw [←h,card_union_of_disjoint h',card_inv,two_mul]

def unpair (U : Finset ℂ) (x : ℂ) := (U.erase x).erase x⁻¹

theorem mem_unpair : y∈unpair U x ↔ y≠x⁻¹ ∧ y≠x ∧ y∈U := by simp [unpair]

theorem unpair_inv (U : Finset ℂ) (x : ℂ) : unpair U x⁻¹=unpair U x := by
  rw [unpair,inv_inv,erase_right_comm];rfl

theorem drop_orientation (hx : x∈U) (hn : x⁻¹≠x) :
    (orientations U).filter (x∈·)=(orientations (unpair U x)).image (insert x) := by
  ext C
  rw [mem_filter,mem_orientations,mem_image]
  constructor
  · rintro ⟨s,hx'⟩
    refine ⟨C.erase x,mem_orientations.mpr ⟨?_,?_⟩,insert_erase hx'⟩
    · intro y hy
      obtain ⟨he,hy⟩ := mem_erase.mp hy
      exact mem_unpair.mpr ⟨fun h => ((s.toggle x hx).mp (h ▸ hy)) hx',he,s.sub hy⟩
    intro y hy
    obtain ⟨hn,hn',hy⟩ := mem_unpair.mp hy
    rw [mem_erase,mem_erase,and_iff_right hn',and_iff_right (mt inv_eq_iff_eq_inv.mp hn)]
    exact s.toggle _ hy
  rintro ⟨D,hD,rfl⟩
  have s := mem_orientations.mp hD
  refine ⟨⟨insert_subset hx (fun y hy => (mem_unpair.mp (s.sub hy)).2.2),?_⟩,mem_insert_self ..⟩
  intro y hy
  by_cases he : y=x
  · subst y
    rw [mem_insert,mem_insert]
    exact iff_of_false (fun h => (mem_unpair.mp (s.sub (h.resolve_left hn))).1 rfl)
      (fun h => h (.inl rfl))
  by_cases hf : y=x⁻¹
  · subst y
    rw [inv_inv]
    exact iff_of_true (mem_insert_self ..) (fun h =>
      (mem_unpair.mp (s.sub ((mem_insert.mp h).resolve_left he))).1 rfl)
  rw [mem_insert,mem_insert,or_iff_right he,or_iff_right (mt inv_eq_iff_eq_inv.mp hf)]
  exact s.toggle y (mem_unpair.mpr ⟨hf,he,hy⟩)

theorem drop_size (hx : x∈U) (hn : x⁻¹≠x) :
    ((orientations U).filter (x∈·)).card=(orientations (unpair U x)).card := by
  rw [drop_orientation hx hn]
  apply card_image_of_injOn
  have he : ∀ A∈orientations (unpair U x), x∉A :=
    fun _ hA h => (mem_unpair.mp ((mem_orientations.mp hA).sub h)).2.1 rfl
  intro A hA B hB h
  have h' := congrArg (fun L : Finset ℂ => L.erase x) h
  rwa [erase_insert (he _ hA),erase_insert (he _ hB)] at h'

theorem orientation_count (hi : ∀ x∈U, x⁻¹∈U) (hn : ∀ x∈U, x⁻¹≠x) (hc : U.card=2*r) :
    (orientations U).card=2^r := by
  induction r generalizing U with
  | zero =>
    have : U=∅ := card_eq_zero.mp (by omega)
    subst U
    have h : orientations ∅={∅} := by
      ext C
      rw [mem_orientations,mem_singleton]
      exact ⟨fun s => subset_empty.mp s.sub,fun e => by subst C;exact ⟨Subset.rfl,by simp⟩⟩
    rw [h,card_singleton,pow_zero]
  | succ r ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by omega)
    have he : ((orientations U).filter (x∉·))=((orientations U).filter (x⁻¹∈·)) := by
      ext C
      rw [mem_filter,mem_filter]
      exact and_congr_right (fun h => ((mem_orientations.mp h).toggle _ hx).symm)
    rw [←card_filter_add_card_filter_not (s:=orientations U) (p:=(x∈·)),he,
      drop_size hx (hn _ hx),drop_size (hi _ hx) (hn _ (hi _ hx)),unpair_inv,←mul_two,
      pow_succ]
    congr 1
    apply ih
    · intro y hy
      obtain ⟨ha,hb,hy⟩ := mem_unpair.mp hy
      exact mem_unpair.mpr ⟨fun e => hb (inv_injective e),mt inv_eq_iff_eq_inv.mp ha,hi _ hy⟩
    · exact fun _ hy => hn _ (mem_unpair.mp hy).2.2
    rw [unpair,card_erase_of_mem (mem_erase.mpr ⟨hn _ hx,hi _ hx⟩),card_erase_of_mem hx]
    omega

def pairs (r : ℕ) := (roots (2*r+1)).erase 1

theorem pairs_card (r : ℕ) : (pairs r).card=2*r := by
  rw [pairs,card_erase_of_mem (one_mem_roots (by omega)),card_roots (by omega)]
  omega

theorem pairs_inv (hx : x∈pairs r) : x⁻¹∈pairs r :=
  mem_erase.mpr ⟨mt inv_eq_one.mp (mem_erase.mp hx).1,inv_mem_roots (by omega) (mem_erase.mp hx).2⟩

theorem pairs_free (hx : x∈pairs r) : x⁻¹≠x := by
  intro h
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  have hv := unit_ne (roots_unit (by omega) hx)
  have he := sq_eq_one_iff.mp (show x^2=1 by rw [pow_two,←mul_inv_cancel₀ hv, h])
  have hm := (mem_roots (by omega)).mp hx
  rw [he.resolve_left hn,(show Odd (2*r+1) from ⟨r,by omega⟩).neg_pow,one_pow] at hm
  norm_num at hm

theorem pairs_count (r : ℕ) : (orientations (pairs r)).card=2^r :=
  orientation_count (fun _ => pairs_inv) (fun _ => pairs_free) (pairs_card _)

theorem Orientation.pairs_size (s : Orientation (pairs r) C) : C.card=r := by
  have h := s.size (fun _ => pairs_inv)
  rw [pairs_card] at h
  omega

end Directions.Corona
