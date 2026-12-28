module

public import Directions.NearMinimum.Pentagon

/-!
# A free choice on each inverse pair of noncentral pentagons

The signed lifts of the punctured roots are antipode-free. The chord
directions plus the radii fill all n-th roots and all their negatives
except the negatives of the four nonidentity fifth roots.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pentagon

variable {n : ℕ} {x y z : ℂ} {f : ℂ → Bool}

def pick (f : ℂ → Bool) (x : ℂ) := if f x then x else -x
def shell (n : ℕ) (f : ℂ → Bool) := (puncture n).image (pick f)
def shape (n : ℕ) (f : ℂ → Bool) := insert 0 (shell n f)
def available (n : ℕ) := roots n \ puncture 5
def colours (n : ℕ) := roots n ∪ (available n).image (-·)

theorem pick_sq (f : ℂ → Bool) (x : ℂ) : (pick f x)^2 = x^2 := by
  unfold pick
  split <;> simp

theorem pick_same (he : f x = f y) : pick f x * pick f y = x*y := by
  simp only [pick,he]
  split <;> simp

theorem pick_other (he : f x ≠ f y) : -(pick f x * pick f y) = x*y := by
  unfold pick
  cases h : f x <;> cases k : f y <;> simp_all

theorem pick_inj (ho : Odd n) (hx : x ∈ puncture n) (hy : y ∈ puncture n)
    (he : (pick f x)^2 = (pick f y)^2) : x = y := by
  rw [pick_sq,pick_sq] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right
    (fun e => roots_free ho _ (mem_erase.mp hy).2 (e ▸ (mem_erase.mp hx).2))

theorem shell_unit (ho : Odd n) (f : ℂ → Bool) : Phase.UnitSet (shell n f) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have hv := roots_unit ho.pos (mem_erase.mp ht).2
  unfold pick
  split <;> simp [hv]

theorem shell_free (ho : Odd n) (f : ℂ → Bool) : AntipodeFree (shell n f) := by
  intro z hz hz'
  have hn := unit_ne (shell_unit ho f _ hz)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨u,hu,he⟩ := mem_image.mp hz'
  have h := pick_inj ho hu ht (f := f) (by rw [he,neg_sq])
  subst u
  exact hn (neg_eq_self.mp he.symm)

theorem shape_size (ho : Odd n) (f : ℂ → Bool) : (shape n f).card = n := by
  rw [shape,card_insert_of_notMem (fun h => unit_ne (shell_unit ho f _ h) rfl),
    shell,card_image_of_injOn,card_puncture ho.pos]
  · have := ho.pos
    omega
  intro t ht u hu he
  exact pick_inj ho ht hu (f := f) (by rw [he])

theorem colours_size (ho : Odd n) (hd : 5 ∣ n) : (colours n).card = 2*n-4 := by
  have hp := ho.pos
  have h5 := Nat.le_of_dvd hp hd
  have hs : puncture 5 ⊆ roots n := (erase_subset ..).trans (five_sub hd hp)
  have hdis : Disjoint (roots n) ((available n).image (-·)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact roots_free ho _ (mem_sdiff.mp hv).1 ht
  rw [colours,card_union_of_disjoint hdis,card_image_of_injective _ neg_injective,
    available,card_sdiff_of_subset hs,card_roots hp,card_puncture (by decide)]
  omega

theorem Paint.avoid (h : Paint n f) (ho : Odd n) (hx : x ∈ puncture n)
    (hy : y ∈ puncture n) (hne : x ≠ y) (he : f x = f y) : x*y ∈ available n := by
  have hxn := (mem_erase.mp hx).2
  have hyn := (mem_erase.mp hy).2
  refine mem_sdiff.mpr ⟨mul_mem_roots ho.pos hxn hyn,?_⟩
  intro hm
  obtain ⟨hn,hm⟩ := (mem_puncture (by decide : 0 < 5)).mp hm
  rw [mul_pow] at hm
  by_cases hx' : x^5 = 1
  · rw [hx',one_mul] at hm
    exact hn (((h.local_pair _ ((mem_puncture (by decide)).mpr ⟨(mem_erase.mp hx).1,hx'⟩) _
      ((mem_puncture (by decide)).mpr ⟨(mem_erase.mp hy).1,hm⟩)).mp he).resolve_left hne)
  have hf := h.constant x hxn (y⁻¹) (inv_mem_roots ho.pos hyn) hx'
    (by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left hm)
  exact h.opposite _ hyn (fun e => hx' (by rwa [e,mul_one] at hm)) (he.symm.trans hf)

theorem Paint.upper (h : Paint n f) (ho : Odd n) : codes (shape n f) ⊆ colours n := by
  have hu := shell_unit ho f
  rw [shape,codes_centre hu]
  refine union_subset ?_ ?_
  · intro d hd
    obtain ⟨u,hu',v,hv,hne,rfl⟩ := mem_codes.mp hd
    rw [code_chord (hu _ hu') (hu _ hv) hne]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    by_cases he : f x = f y
    · rw [pick_same he]
      exact mem_union_right _ (mem_image_of_mem _ (h.avoid ho hx hy
        (ne_of_apply_ne (pick f) hne) he))
    rw [pick_other he]
    exact mem_union_left _ (mul_mem_roots ho.pos (mem_erase.mp hx).2 (mem_erase.mp hy).2)
  intro d hd
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
  rw [pick_sq,pow_two]
  exact mem_union_left _ (mul_mem_roots ho.pos (mem_erase.mp hx).2 (mem_erase.mp hx).2)

theorem shell_radii (ho : Odd n) (f : ℂ → Bool) :
    (shell n f).image (·^2) = puncture n := by
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    rw [pick_sq]
    have hv := (mem_erase.mp ht).2
    refine mem_erase.mpr ⟨?_,by rw [pow_two]; exact mul_mem_roots ho.pos hv hv⟩
    intro he
    have he' : t^2 = (1 : ℂ)^2 := by rwa [one_pow]
    exact roots_free ho _ (one_mem_roots ho.pos)
      (((sq_eq_sq_iff_eq_or_eq_neg.mp he').resolve_left (mem_erase.mp ht).1) ▸ hv)
  rw [(shell_free ho f).squares_card (Subset.refl _),shell,card_image_of_injOn]
  intro t ht u hu he
  exact pick_inj ho ht hu (f := f) (by rw [he])

theorem shell_chord (ho : Odd n) (f : ℂ → Bool) (hx : x ∈ puncture n)
    (hy : y ∈ puncture n) (hne : x ≠ y) :
    -(pick f x * pick f y) ∈ codes (shell n f) := by
  have a := mem_image_of_mem (pick f) hx
  have b := mem_image_of_mem (pick f) hy
  have hn : pick f x ≠ pick f y := fun e => hne (pick_inj ho hx hy (f := f) (by rw [e]))
  rw [← code_chord (shell_unit ho f _ a) (shell_unit ho f _ b) hn]
  exact code_sub_mem a b hn

theorem puncture_inv (hp : 0 < n) (hx : x ∈ puncture n) : x⁻¹ ∈ puncture n :=
  mem_erase.mpr ⟨by simpa using (mem_erase.mp hx).1,inv_mem_roots hp (mem_erase.mp hx).2⟩

theorem Paint.identity (h : Paint n f) (ho : Odd n) (hn : 5 < n) :
    1 ∈ codes (shell n f) := by
  obtain ⟨x,hx,hne⟩ := outside_exists hn
  have hx' : x ∈ puncture n := mem_erase.mpr ⟨fun e => hne (by rw [e,one_pow]),hx⟩
  have ht := shell_chord ho f hx' (puncture_inv ho.pos hx') (inv_ne ho hx').symm
  rwa [pick_other (h.opposite x hx hne),mul_inv_cancel₀ (unit_ne (roots_unit ho.pos hx))] at ht


theorem Paint.both (h : Paint n f) (b : Bool) : ∃ y ∈ puncture 5, f y = b := by
  have hc := card_puncture (by decide : 0 < 5)
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp
    (show 2 < (puncture 5).card by omega)
  by_contra! hn
  have e (u : ℂ) (hu : u ∈ puncture 5) : f x = f u := by
    have a := hn x hx
    have c := hn u hu
    cases b <;> cases ha : f x <;> cases hb : f u <;> simp_all
  exact hyz (mul_left_cancel₀ (unit_ne (roots_unit (by decide : 0 < 5) (mem_erase.mp hx).2))
    ((((h.local_pair _ hx _ hy).mp (e _ hy)).resolve_left hxy).trans
      (((h.local_pair _ hx _ hz).mp (e _ hz)).resolve_left hxz).symm))

theorem Paint.minus_identity (h : Paint n f) (ho : Odd n) (hd : 5 ∣ n) :
    -1 ∈ codes (shell n f) := by
  obtain ⟨u,hu,_⟩ := h.both true
  have hp := puncture_inv (by decide : 0 < 5) hu
  have hm := mul_inv_cancel₀ (unit_ne (roots_unit (by decide : 0 < 5) (mem_erase.mp hu).2))
  have hh := shell_chord ho f (five_puncture hd ho.pos hu) (five_puncture hd ho.pos hp)
    (inv_ne (by decide : Odd 5) hu).symm
  rwa [pick_same ((h.local_pair _ hu _ hp).mpr (Or.inr hm)),hm] at hh

theorem Paint.all_minus (h : Paint n f) (ho : Odd n) (hd : 5 ∣ n)
    (hz : z ∈ available n) : -z ∈ codes (shell n f) := by
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  by_cases e : z = 1
  · rw [e]
    exact h.minus_identity ho hd
  have h5 : z^5 ≠ 1 := fun h => hn ((mem_puncture (by decide)).mpr ⟨e,h⟩)
  obtain ⟨x,hx,hf⟩ := h.both (f z)
  have hxn := five_puncture hd ho.pos hx
  have hx0 := unit_ne (roots_unit ho.pos (mem_erase.mp hxn).2)
  have hx5 := ((mem_puncture (by decide : 0 < 5)).mp hx).2
  let y := z/x
  have hy5 : z^5 = y^5 := by unfold y; rw [div_pow,hx5,div_one]
  have hy : y ∈ puncture n := by
    refine mem_erase.mpr ⟨fun e' => h5 (by rw [hy5,e',one_pow]),?_⟩
    unfold y
    rw [div_eq_mul_inv]
    exact mul_mem_roots ho.pos hz
      (inv_mem_roots ho.pos (mem_erase.mp hxn).2)
  have he : f x = f y := hf.trans (h.constant _ hz _ (mem_erase.mp hy).2 h5 hy5)
  have ht := shell_chord ho f hxn hy (fun h => h5 (by rw [hy5,← h,hx5]))
  rwa [pick_same he,show x*y = z from mul_div_cancel₀ z hx0] at ht

theorem Paint.codes_eq (h : Paint n f) (ho : Odd n) (hd : 5 ∣ n) (hn : 5 < n) :
    codes (shape n f) = colours n := by
  refine Subset.antisymm (h.upper ho) ?_
  rw [shape,codes_centre (shell_unit ho f),shell_radii ho]
  apply union_subset
  · intro t ht
    by_cases he : t = 1
    · exact mem_union_left _ (he.symm ▸ h.identity ho hn)
    exact mem_union_right _ (mem_erase.mpr ⟨he,ht⟩)
  exact image_subset_iff.mpr fun _ hz => mem_union_left _ (h.all_minus ho hd hz)

theorem Paint.pentagon (h : Paint n f) (ho : Odd n) (hd : 5 ∣ n) (hn : 5 < n) :
    ∃ c : ℂ, c ≠ 0 ∧ layer 5 c ⊆ shell n f := by
  obtain ⟨x,hx,hne⟩ := outside_exists hn
  have hx' : x ∈ puncture n := mem_erase.mpr ⟨fun e => hne (by rw [e,one_pow]),hx⟩
  refine ⟨pick f x,unit_ne (shell_unit ho f _ (mem_image_of_mem (pick f) hx')),?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have hxy := mul_mem_roots ho.pos hx (five_sub hd ho.pos hy)
  have he : x^5 = (x*y)^5 := by rw [mul_pow,(mem_roots (by decide : 0 < 5)).mp hy,mul_one]
  have hf := h.constant _ hx _ hxy hne he
  refine mem_image.mpr ⟨x*y,mem_erase.mpr ⟨fun e => hne (by rw [he,e,one_pow]),hxy⟩,?_⟩
  simp only [pick,hf]
  split <;> simp

theorem Paint.valid (h : Paint n f) (ho : Odd n) (hd : 5 ∣ n) (hn : 5 < n) :
    General (shape n f) ∧ SingleInterior (shape n f) 0 ∧
      (lines (shape n f)).card = 2*n-4 := by
  have hg := general_insert_zero (shell_unit ho f) (shell_free ho f)
  refine ⟨hg,unit_single (shell_unit ho f) hg ?_,by
    rw [card_lines,h.codes_eq ho hd hn,colours_size ho hd]⟩
  obtain ⟨c,hc,hs⟩ := h.pentagon ho hd hn
  let F := multiplyBy c hc
  have he : (roots 5).image F ⊆ insert 0 (shell n f) := hs.trans (subset_insert ..)
  have hi := centre_interior (by decide : 3 ≤ 5) (Subset.refl (roots 5))
  have hi' := Set.mem_image_of_mem F hi
  rw [affine_interior_hull,show F 0 = 0 by simp [F]] at hi'
  exact interior_mono (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr he)) hi'

end Pentagon

/-- The second arithmetic family starts at n = 15 among odd sizes. -/
theorem pentagon_four {n : ℕ} (hn : 5 < n) (hd : 5 ∣ n) : 2*n-4 ∈ spectrum n := by
  by_cases he : Even n
  · exact even_four hn he
  have ho := Nat.not_even_iff_odd.mp he
  have hp := Pentagon.standard_paint ho (isPrimitiveRoot_exp 5 (by decide))
  obtain ⟨hg,hi,hl⟩ := hp.valid ho hd hn
  exact ⟨_,_,Pentagon.shape_size ho _,hg,hi,hl⟩

theorem realize_four {n : ℕ} (hn : 6 ≤ n) (h : Even n ∨ 5 ∣ n) : 2*n-4 ∈ spectrum n :=
  h.elim (even_four hn) (pentagon_four hn)

end Directions
