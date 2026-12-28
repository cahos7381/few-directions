module

public import Directions.NearMinimum.OddRim
public import Directions.NearMinimum.PaintParameters
public import Directions.Occupancy.Winding
public import Directions.Occupancy.Upper

/-!
# Two missing directions on a signed regular polygon

For odd a, the radii give all a-th roots. The surplus chord codes
are the negatives of the same-colour restricted products.
Three missing products would force a triangle with three colours.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon

variable {a : ℕ} {x y s : ℂ} {f : ℂ → Bool}

def boundary (a : ℕ) (f : ℂ → Bool) : Finset ℂ := (roots a).image (pick f)
def shape (a : ℕ) (f : ℂ → Bool) := insert 0 (boundary a f)

def Absent (a : ℕ) (f : ℂ → Bool) (s : ℂ) : Prop :=
  s ∈ roots a ∧ ∀ x ∈ roots a, ∀ y ∈ roots a, x ≠ y → x*y = s → f x ≠ f y

def lost (a : ℕ) (f : ℂ → Bool) := (roots a).filter (fun t => -t ∉ codes (shape a f))

theorem sq_inj (ho : Odd a) (hx : x ∈ roots a) (hy : y ∈ roots a) (he : x^2 = y^2) :
    x = y :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (fun e => roots_free ho _ hy (e ▸ hx))

theorem pick_eq (ho : Odd a) (hx : x ∈ roots a) (hy : y ∈ roots a)
    {h : ℂ → Bool} (he : pick f x = pick h y) : x = y :=
  sq_inj ho hx hy (by rw [← pick_sq f,← pick_sq h y,he])

theorem pick_mem (f : ℂ → Bool) (hx : x ∈ roots a) : pick f x ∈ boundary a f :=
  mem_image_of_mem _ hx

theorem boundary_card (ho : Odd a) (f : ℂ → Bool) : (boundary a f).card = a := by
  rw [boundary,card_image_of_injOn,card_roots ho.pos]
  exact fun _ hx _ hy he => pick_eq ho hx hy he

theorem boundary_unit (ho : Odd a) (f : ℂ → Bool) : Phase.UnitSet (boundary a f) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  unfold pick
  split <;> simp [roots_unit ho.pos hu]

theorem boundary_free (ho : Odd a) (f : ℂ → Bool) : AntipodeFree (boundary a f) := by
  intro z hz hn
  have hv := unit_ne (boundary_unit ho f _ hz)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hh,he⟩ := mem_image.mp hn
  have h := sq_inj ho hh hu (by rw [← pick_sq f,← pick_sq f u,he,neg_sq])
  subst v
  exact hv (neg_eq_self.mp he.symm)

theorem size (ho : Odd a) (f : ℂ → Bool) : (shape a f).card = a+1 := by
  rw [shape,card_insert_of_notMem (fun h => unit_ne (boundary_unit ho f _ h) rfl),
    boundary_card ho]

theorem sq_mem (ho : Odd a) (hx : x ∈ roots a) : x^2 ∈ roots a := by
  rw [pow_two]
  exact mul_mem_roots ho.pos hx hx

theorem radii (ho : Odd a) (f : ℂ → Bool) : (boundary a f).image (·^2) = roots a := by
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    rw [pick_sq]
    exact sq_mem ho ht
  rw [(boundary_free ho f).squares_card (Subset.refl _),boundary_card ho,card_roots ho.pos]

theorem lost_iff (ho : Odd a) : s ∈ lost a f ↔ Absent a f s := by
  rw [lost,mem_filter,shape,codes_centre (boundary_unit ho f),radii ho]
  constructor
  · rintro ⟨hs,hn⟩
    refine ⟨hs,fun x hx y hy hxy he hf => hn (mem_union_left _ ?_)⟩
    have hp := pick_mem f hx
    have hq := pick_mem f hy
    have hn' : pick f x ≠ pick f y := fun e => hxy (pick_eq ho hx hy e)
    refine mem_codes.mpr ⟨_,hp,_,hq,hn',?_⟩
    rw [code_chord (boundary_unit ho f _ hp) (boundary_unit ho f _ hq) hn',pick_same hf,he]
  rintro ⟨hs,h⟩
  refine ⟨hs,fun ht => ?_⟩
  obtain ⟨u,hu,v,hv,hne,he⟩ := mem_codes.mp ((mem_union.mp ht).resolve_right (roots_free ho _ hs))
  rw [code_chord (boundary_unit ho f _ hu) (boundary_unit ho f _ hv) hne] at he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  by_cases hf : f x = f y
  · rw [pick_same hf,neg_inj] at he
    exact h _ hx _ hy (ne_of_apply_ne _ hne) he hf
  rw [pick_other hf] at he
  exact roots_free ho _ hs (he ▸ mul_mem_roots ho.pos hx hy)

theorem count (ho : Odd a) (f : ℂ → Bool) :
    (lines (shape a f)).card + (lost a f).card = 2*a := by
  have he : codes (shape a f) = roots a ∪ (roots a \ lost a f).image (-·) := by
    apply Subset.antisymm
    · intro z hz
      have h := hz
      rw [shape,codes_centre (boundary_unit ho f),radii ho] at h
      rcases mem_union.mp h with hc|hc
      · obtain ⟨u,hu,v,hv,hne,rfl⟩ := mem_codes.mp hc
        rw [code_chord (boundary_unit ho f _ hu) (boundary_unit ho f _ hv) hne] at hz ⊢
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
        have hr := mul_mem_roots ho.pos hx hy
        by_cases hf : f x = f y
        · rw [pick_same hf] at hz ⊢
          exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
            ⟨hr,fun ht => (mem_filter.mp ht).2 hz⟩))
        rw [pick_other hf]
        exact mem_union_left _ hr
      exact mem_union_left _ hc
    refine union_subset ?_ ?_
    · rw [shape,codes_centre (boundary_unit ho f),radii ho]
      exact subset_union_right ..
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    exact by_contra (fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩))
  have hd : Disjoint (roots a) ((roots a \ lost a f).image (-·)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact roots_free ho _ (mem_sdiff.mp hv).1 ht
  have hs : lost a f ⊆ roots a := filter_subset ..
  rw [card_lines,he,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,
    add_assoc,card_sdiff_add_card_eq_card hs,card_roots ho.pos,two_mul]

theorem quotient (ho : Odd a) (hx : x ∈ roots a) (hy : y ∈ roots a) :
    x/y ∈ roots a := by
  rw [div_eq_mul_inv]
  exact mul_mem_roots ho.pos hx (inv_mem_roots ho.pos hy)

theorem two (ho : Odd a) (f : ℂ → Bool) : (lost a f).card ≤ 2 := by
  by_contra! hc
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp hc
  rw [lost_iff ho] at hu hv hw
  obtain ⟨x,hx,h⟩ := exists_sqrt_root ho (quotient ho (mul_mem_roots ho.pos hu.1 hv.1) hw.1)
  have h0 := unit_ne (roots_unit ho.pos hx)
  have hy := quotient ho hu.1 hx
  have hz := quotient ho hv.1 hx
  have hxy : x * (u/x) = u := mul_div_cancel₀ _ h0
  have hxz : x * (v/x) = v := mul_div_cancel₀ _ h0
  have hyz : u/x * (v/x) = w := by
    rw [div_mul_div_comm,← pow_two,h,div_div_eq_mul_div]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (unit_ne (roots_unit ho.pos hu.1))
      (unit_ne (roots_unit ho.pos hv.1)))
  have h1 := hu.2 _ hx _ hy (fun e => hvw (hxz.symm.trans (by rw [← e] at hyz; exact hyz))) hxy
  have h2 := hv.2 _ hx _ hz (fun e => huw (hxy.symm.trans
    (by rw [← e,mul_comm] at hyz; exact hyz))) hxz
  have h3 := hw.2 _ hy _ hz (fun e => huv (hxy.symm.trans (by rw [e]; exact hxz))) hyz
  cases h4 : f x <;> cases h5 : f (u/x) <;> cases h6 : f (v/x) <;> simp_all

theorem exactly {t : ℂ} (ho : Odd a) (hs : Absent a f s) (ht : Absent a f t) (hne : s ≠ t) :
    lost a f = {s,t} := by
  refine (eq_of_subset_of_card_le (insert_subset ((lost_iff ho).mpr hs)
    (singleton_subset_iff.mpr ((lost_iff ho).mpr ht))) ?_).symm
  rw [card_pair hne]
  exact two ho f

theorem realize {t : ℂ} (ho : Odd a) (hs : Absent a f s) (ht : Absent a f t) (hne : s ≠ t) :
    (lines (shape a f)).card + 2 = 2*a := by
  have h := count ho f
  rwa [exactly ho hs ht hne,card_pair hne] at h

theorem signed_of_fold {V X Y A : Finset ℂˣ}
    (h : Phase.Folded V A X Y) (hv : X ∪ Y = V) (hh : IsFiniteSubgroup V)
    (ho : Odd a) (ha : A.card = a) : ∃ f, coords A = boundary a f := by
  have hs := h.size
  rw [hv,ha] at hs
  have hc := hh.coords_eq_roots
  rw [hs] at hc
  refine ⟨fun z => decide (z ∈ coords X),Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← hc,← hv] at hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    simp only [pick,decide_eq_true_eq,mem_coords]
    split
    next ht => exact mem_coords.mpr (h.mem_plus.mp ht).1
    next ht => exact mem_coords.mpr (h.mem_minus.mp ((mem_union.mp hu).resolve_left ht)).1
  rw [card_coords,ha,boundary_card ho]

theorem signed {P : Finset ℂ} {p : ℂ} (hg : General P) (hp : p ∈ P)
    (he : CentredEllipse P p) (hn : 148 ≤ P.card) (hm : (lines P).card + 4 = 2*P.card)
    (hev : Even P.card) :
    ∃ (F : PlaneMap) (f : ℂ → Bool), F p = 0 ∧ P.image F = shape (P.card-1) f ∧
      (lost (P.card-1) f).card = 2 := by
  obtain ⟨F,B,hF,heq,hc,h1,hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_coords] at hc
  have ho : Odd (P.card-1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hev; omega
  have ha : A.card = P.card-1 := by omega
  obtain ⟨V,X,Y,hpair,hfold,hv,_⟩ := Phase.actual_even (hg'.antipodeFree hu)
    (mem_coords.mp h1) hu (by omega) (by unfold Phase.width; omega) (ha.symm ▸ ho)
  obtain ⟨f,h⟩ := signed_of_fold hfold hv hpair.group ho ha
  have h' : P.image F = shape (P.card-1) f := by rw [heq,h]; rfl
  refine ⟨F,f,hF,h',?_⟩
  have := count ho f
  rw [← h',card_lines_affine] at this
  omega

end EvenRim

end Directions
