module

public import Directions.Occupancy.Transversal

/-!
# A signed product set below twice the size lives in a finite group

The sign e is the unique involution. Squaring identifies antipodal pairs.
A small signed doubling constant then gives ordinary doubling less than
three halves downstairs, with no appeal to a structural theorem.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Signed

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B U H : Finset G} {e x y : G}

structure Sign (e : G) : Prop where
  ne : e ≠ 1
  sq : e*e = 1
  roots : ∀ x y : G, x*x = y*y → x = y ∨ x = e*y

def Free (e : G) (A : Finset G) : Prop := ∀ x ∈ A, e*x ∉ A

def diagonal (A : Finset G) := A.image (fun x => x*x)
def signed (e : G) (A : Finset G) := A*A ∪ translate e (diagonal A)
def ambient (e : G) (A : Finset G) := A*A ∪ translate e (A*A)

theorem Free.disjoint (ha : Free e A) : Disjoint A (translate e A) := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hz'
  exact ha x hx hz

theorem Free.le (ha : Free e A) (hs : A ⊆ U) (he : e ∈ U) (hu : IsFiniteSubgroup U) :
    2 * A.card ≤ U.card := by
  have hsub : A ∪ translate e A ⊆ U :=
    union_subset hs ((translate_subset_mul he).trans (TwoAtom.prod_sub hu (Subset.refl _) hs))
  have := card_le_card hsub
  rwa [card_union_of_disjoint ha.disjoint, card_translate, ← two_mul] at this

theorem Free.diagonal_card (ha : Free e A) (he : Sign e) : (diagonal A).card = A.card := by
  refine card_image_of_injOn ?_
  intro x hx y hy h
  exact (he.roots x y h).resolve_right (fun he => ha _ hy (he ▸ hx))

theorem diagonal_sub (A : Finset G) : diagonal A ⊆ A*A :=
  image_subset_iff.mpr (fun _ h => mul_mem_mul h h)

theorem diagonal_prod (A : Finset G) : diagonal (A*A) = diagonal A * diagonal A := by
  ext t
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hu
    rw [mul_mul_mul_comm]
    exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  intro ht
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rw [mul_mul_mul_comm]
  exact mem_image_of_mem (fun z => z*z) (mul_mem_mul hx hy)

theorem mem_ambient (he : Sign e) : x ∈ ambient e A ↔ x*x ∈ diagonal A * diagonal A := by
  rw [← diagonal_prod]
  constructor
  · intro hx
    rcases mem_union.mp hx with ha | ha
    · exact mem_image_of_mem _ ha
    obtain ⟨y, hy, rfl⟩ := mem_translate_iff.mp ha
    rw [mul_mul_mul_comm, he.sq, one_mul]
    exact mem_image_of_mem _ hy
  intro hx
  obtain ⟨y, hy, hy'⟩ := mem_image.mp hx
  rcases he.roots _ _ hy'.symm with h | h
  · exact mem_union_left _ (h.symm ▸ hy)
  exact mem_union_right _ (h.symm ▸ mem_translate hy)

theorem ambient_card (he : Sign e) (A : Finset G) :
    (ambient e A).card = 2 * (diagonal A * diagonal A).card := by
  have hm : Set.MapsTo (fun z => z*z) (↑(ambient e A) : Set G)
      ↑(diagonal A * diagonal A) := fun _ hz => (mem_ambient he).mp hz
  rw [card_eq_sum_card_fiberwise hm, Nat.mul_comm 2]
  apply sum_const_nat
  intro z hz
  rw [← diagonal_prod] at hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have h : ((ambient e A).filter (fun t => t*t = x*x)) = {x, e*x} := by
    ext t
    rw [mem_filter, mem_insert, mem_singleton]
    refine ⟨fun h => he.roots _ _ h.2, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨mem_union_left _ hx, rfl⟩
    · exact ⟨mem_union_right _ (mem_translate hx), by rw [mul_mul_mul_comm, he.sq, one_mul]⟩
  rw [h, card_pair (fun heq => he.ne (mul_right_cancel (heq.symm.trans (one_mul _).symm)))]

theorem ambient_bound (ha : Free e A) (he : Sign e) :
    (ambient e A).card + A.card ≤ 2 * (signed e A).card := by
  let R := signed e A
  have hsub : ambient e A ⊆ R ∪ translate e R :=
    union_subset_union (subset_union_left ..) (translate_mono _ (subset_union_left ..))
  have hcommon : translate e (diagonal A) ⊆ R ∩ translate e R :=
    subset_inter (subset_union_right ..)
      (translate_mono _ ((diagonal_sub _).trans (subset_union_left ..)))
  have hl := card_le_card hsub
  have hc := card_le_card hcommon
  rw [card_translate, ha.diagonal_card he] at hc
  have hh := card_union_add_card_inter R (translate e R)
  rw [card_translate] at hh
  change _ ≤ 2*R.card
  omega

theorem subgroup_of_small (h1 : 1 ∈ B) (hl : 2*(B*B).card < 3*B.card) :
    IsFiniteSubgroup (B*B) := by
  let U := Subgroup.closure (B : Set G)
  have ha : ∀ a ∈ B, a ∈ U := fun _ hx => Subgroup.subset_closure hx
  by_cases hgap : ∃ u ∈ U, u ∉ B*B
  · obtain ⟨H, hh, hmin⟩ := Atom.subgroup_atom h1 ha hgap
    have hn : ¬ B ⊆ H := by
      intro hs
      have hu : U ≤ hh.subgroup := (Subgroup.closure_le _).mpr hs
      obtain ⟨x, hx, hn⟩ := hmin.gap
      exact hn (subset_mul_right _ h1 (hu hx))
    obtain ⟨g, hg, hgn⟩ := not_subset.mp hn
    have hc := card_le_card (union_subset (subset_mul_right H h1) (translate_subset_mul hg))
    rw [hh.card_two_cosets hgn] at hc
    have hle := hmin.least B ⟨⟨1,h1⟩,ha,hgap⟩
    have := card_le_card (subset_mul_left B hh.one_mem)
    omega
  push Not at hgap
  have hs := Atom.prod_sub ha ha
  exact ⟨hgap _ U.one_mem, fun {_ _} hx hy => hgap _ (U.mul_mem (hs _ hx) (hs _ hy)),
    fun {_} hx => hgap _ (U.inv_mem (hs _ hx))⟩

structure Small (e : G) (A : Finset G) : Prop where
  sign : Sign e
  free : Free e A
  one : 1 ∈ A
  width : (signed e A).card < 2 * A.card

theorem Small.group (h : Small e A) : IsFiniteSubgroup (ambient e A) := by
  have hh := ambient_bound h.free h.sign
  rw [ambient_card h.sign] at hh
  have hw := h.width
  have hd := h.free.diagonal_card h.sign
  have h1 : 1 ∈ diagonal A := mem_image.mpr ⟨1,h.one,one_mul _⟩
  have hsub := subgroup_of_small h1 (by omega)
  refine ⟨(mem_ambient h.sign).mpr (by rw [one_mul]; exact hsub.one_mem), ?_, ?_⟩
  · intro x y hx hy
    rw [mem_ambient h.sign, mul_mul_mul_comm]
    exact hsub.mul_mem ((mem_ambient h.sign).mp hx) ((mem_ambient h.sign).mp hy)
  · intro x hx
    rw [mem_ambient h.sign, ← mul_inv_rev]
    exact hsub.inv_mem ((mem_ambient h.sign).mp hx)

theorem Small.sub (h : Small e A) : A ⊆ ambient e A :=
  (subset_mul_left _ h.one).trans (subset_union_left ..)

theorem Small.mem (h : Small e A) : e ∈ ambient e A :=
  mem_union_right _ (self_mem_translate (by simpa using mul_mem_mul h.one h.one))

theorem Small.sign_mem (h : Small e A) (hh : IsFiniteSubgroup H) (ha : A ⊆ H) : e ∈ H := by
  have hcap : ¬ Disjoint (A*A) (translate e (diagonal A)) := by
    intro hd
    have hw := h.width
    rw [signed,card_union_of_disjoint hd,card_translate,h.free.diagonal_card h.sign] at hw
    have := card_le_card (subset_mul_left A h.one)
    omega
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hcap
  obtain ⟨t,ht,rfl⟩ := mem_translate_iff.mp hz'
  have hs := TwoAtom.prod_sub hh ha ha
  have := hh.mul_mem (hs hz) (hh.inv_mem (hs (diagonal_sub _ ht)))
  rwa [mul_inv_cancel_right] at this

theorem Small.generates (h : Small e A) : TwoAtom.Generates (ambient e A) A := by
  intro D _ hd ha
  have he := h.sign_mem hd ha
  have hs := TwoAtom.prod_sub hd ha ha
  exact union_subset hs ((translate_subset_mul he).trans (TwoAtom.prod_sub hd (Subset.refl _) hs))

end Signed

end Directions
