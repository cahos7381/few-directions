module

public import Directions.NearMinimum.ArcSwitch

/-!
# Counting the directions after arbitrary antipodal switches

The description in terms of Hit is exact. This also verifies that the
direction count can be read from the residue calculation for every
choice of primitive root.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Phase

variable {a i j k : ℕ} {g : ℂ} {f : ℕ → ℕ} {z : ℂ}

def select (g : ℂ) (a : ℕ) (f : ℕ → ℕ) :=
  (range a).image (fun i => g ^ f i)

theorem mem_select : z ∈ select g a f ↔ ∃ i < a, g ^ f i = z := by
  simp only [select,mem_image,mem_range]

theorem Choice.square (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a))
    (hi : i < a) : (g ^ f i)^2 = g^(2*i) := by
  rw [← pow_mul,mul_comm (f i)]
  rcases hf i hi with h | h
  · rw [h]
  rw [h,mul_add,pow_add,hg.pow_eq_one,one_mul]

theorem Choice.inj (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a))
    (hi : i < a) (hj : j < a) (he : g ^ f i = g ^ f j) : i = j := by
  have e : g^(2*i) = g^(2*j) := by rw [← hf.square hg hi,← hf.square hg hj,he]
  have := hg.pow_inj (by omega) (by omega) e
  omega

theorem Choice.card (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a)) :
    (select g a f).card = a := by
  rw [select,card_image_of_injOn,card_range]
  intro i hi j hj
  exact hf.inj hg (mem_range.mp hi) (mem_range.mp hj)

theorem select_unit (hg : IsPrimitiveRoot g (2*a)) (ha : 0 < a) (f : ℕ → ℕ) :
    UnitSet (select g a f) := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := mem_select.mp hz
  rw [norm_pow,norm_eq_one_of_pow_eq_one hg.pow_eq_one (by omega),one_pow]

theorem Choice.free (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a)) :
    AntipodeFree (select g a f) := by
  intro z hz hn
  have hz0 := unit_ne (select_unit hg (show 0 < a from by
    obtain ⟨i,hi,_⟩ := mem_select.mp hz; omega) _ _ hz)
  obtain ⟨i,hi,rfl⟩ := mem_select.mp hz
  obtain ⟨j,hj,he⟩ := mem_select.mp hn
  have e : g^(2*j) = g^(2*i) := by rw [← hf.square hg hi,← hf.square hg hj,he,neg_sq]
  have := hg.pow_inj (by omega) (by omega) e
  rw [show j = i by omega] at he
  exact hz0 (neg_eq_self.mp he.symm)

theorem pow_wrap (hg : IsPrimitiveRoot g (2*a)) (hi : i < 4*a) (hj : j < 2*a) :
    g^i = g^j ↔ i = j ∨ i = 2*a+j := by
  constructor
  · intro he
    by_cases h : i < 2*a
    · exact Or.inl (hg.pow_inj h hj he)
    have e : g^(i-2*a) = g^j := by
      rwa [← one_mul (g^_),← hg.pow_eq_one,← pow_add,Nat.add_sub_of_le (by omega)]
    have := hg.pow_inj (by omega) hj e
    omega
  rintro (rfl|rfl)
  · rfl
  rw [pow_add,hg.pow_eq_one,one_mul]

theorem Choice.squares (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a)) (hj : j < 2*a) :
    -(g^j) ∈ (select g a f).image (· ^ 2) ↔ j%2 = a%2 := by
  have h (i : ℕ) (hi : i < a) :
      (g^f i)^2 = -(g^j) ↔ a+2*i = j ∨ a+2*i = 2*a+j := by
    rw [hf.square hg hi,← neg_eq_iff_eq_neg,← neg_one_mul,← half_neg hg (by omega),← pow_add,
      pow_wrap hg (by omega) hj]
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_select.mp hx
    have := (h i hi).mp he
    omega
  intro he
  by_cases h' : a ≤ j
  · exact mem_image.mpr ⟨_,mem_select.mpr ⟨(j-a)/2,by omega,rfl⟩,(h _ (by omega)).mpr (by omega)⟩
  exact mem_image.mpr ⟨_,mem_select.mpr ⟨(j+a)/2,by omega,rfl⟩,(h _ (by omega)).mpr (by omega)⟩

theorem Choice.hit (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a)) (hj : j < 2*a) :
    -(g^j) ∈ codes (insert 0 (select g a f)) ↔ Hit a f j := by
  have hu := select_unit hg (by omega) f
  rw [codes_centre hu,mem_union,or_comm,hf.squares hg hj,Hit]
  apply or_congr_right
  have h (i k : ℕ) (hi : i < a) (hk : k < a) :
      g ^ f i * g ^ f k = g^j ↔ f i + f k = j ∨ f i + f k = 2*a+j := by
    have := hf i hi
    have := hf k hk
    rw [← pow_add,pow_wrap hg (by omega) hj]
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,hne,he⟩ := mem_codes.mp hz
    rw [code_chord (hu _ hx) (hu _ hy) hne,neg_inj] at he
    obtain ⟨i,hi,rfl⟩ := mem_select.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_select.mp hy
    exact ⟨i,hi,k,hk,fun e => hne (by rw [e]),(h i k hi hk).mp he⟩
  rintro ⟨i,hi,k,hk,hne,he⟩
  have hx : g ^ f i ∈ select g a f := mem_select.mpr ⟨_,hi,rfl⟩
  have hy : g ^ f k ∈ select g a f := mem_select.mpr ⟨_,hk,rfl⟩
  have hn : g ^ f i ≠ g ^ f k := fun e => hne (hf.inj hg hi hk e)
  refine mem_codes.mpr ⟨_,hx,_,hy,hn,?_⟩
  rw [code_chord (hu _ hx) (hu _ hy) hn,(h i k hi hk).mpr he]


theorem Choice.count (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a)) (hk : k < 2*a)
    (hh : ∀ j < 2*a, Hit a f j ↔ j ≠ k) :
    (lines (insert 0 (select g a f))).card = 2*a-1 := by
  have ha : 0 < a := by omega
  have hm : 0 < 2*a := by omega
  have hu := select_unit hg ha f
  have hx (x : ℂ) (h : x ∈ select g a f) : x ∈ roots (2*a) := by
    obtain ⟨i,hi,rfl⟩ := mem_select.mp h
    rw [mem_roots hm,← pow_mul,mul_comm,pow_mul,hg.pow_eq_one,one_pow]
  have hn : (-1 : ℂ) ∈ roots (2*a) := by
    rw [mem_roots hm,Even.neg_one_pow (even_two_mul a)]
  have sub : ∀ z ∈ codes (insert 0 (select g a f)), -z ∈ roots (2*a) := by
    rw [codes_centre hu]
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx',y,hy,hne,rfl⟩ := mem_codes.mp h
      rw [code_chord (hu _ hx') (hu _ hy) hne,neg_neg]
      exact mul_mem_roots hm (hx _ hx') (hx _ hy)
    obtain ⟨x,hx',rfl⟩ := mem_image.mp h
    rw [← neg_one_mul,pow_two]
    exact mul_mem_roots hm hn (mul_mem_roots hm (hx _ hx') (hx _ hx'))
  have eq : codes (insert 0 (select g a f)) =
      ((range (2*a)).erase k).image (fun j => -(g^j)) := by
    ext z
    constructor
    · intro hz
      have : NeZero (2*a) := ⟨hm.ne'⟩
      obtain ⟨j,hj,he⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hm).mp (sub _ hz))
      have e : -(g^j) = z := by rw [he,neg_neg]
      have h := (hh j hj).mp ((hf.hit hg hj).mp (e.symm ▸ hz))
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨h,mem_range.mpr hj⟩,e⟩
    intro hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (hf.hit hg (mem_range.mp hj)).mpr ((hh j (mem_range.mp hj)).mpr hne)
  rw [card_lines,eq,card_image_of_injOn,card_erase_of_mem (mem_range.mpr hk),card_range]
  intro i hi j hj he
  exact hg.pow_inj (mem_range.mp (mem_of_mem_erase hi))
    (mem_range.mp (mem_of_mem_erase hj)) (neg_inj.mp he)

theorem Choice.realize (hf : Choice a f) (hg : IsPrimitiveRoot g (2*a))
    (hr : g.re < 0) (ha : 3 ≤ a) (h0 : ∀ i < 3, f i = i)
    (hk : k < 2*a) (hh : ∀ j < 2*a, Hit a f j ↔ j ≠ k) :
    2*a-1 ∈ spectrum (a+1) := by
  have hu := select_unit hg (by omega) f
  have hG := general_insert_zero hu (hf.free hg)
  have hc : (insert 0 (select g a f)).card = a+1 := by
    rw [card_insert_of_notMem (fun h => unit_ne (hu _ h) rfl),hf.card hg]
  have hp (i : ℕ) (hi : i < 3) : g^i ∈ select g a f :=
    mem_select.mpr ⟨i,by omega,by rw [h0 i hi]⟩
  have hgp := hp 1 (by decide)
  have h1 := hp 0 (by decide)
  rw [pow_one] at hgp
  rw [pow_zero] at h1
  have hn := winding_nonvertex (P := insert 0 (select g a f)) (hu _ hgp) hr
    (mem_insert_of_mem hgp) (mem_insert_of_mem h1) (mem_insert_of_mem (hp 2 (by decide)))
  refine ⟨_,_,hc,hG,unit_single hu hG ?_,hf.count hg hk hh⟩
  by_contra h
  exact hn (hG.vertex_of_not_interior (mem_insert_self ..) h (hG.hull_interior (by omega)))

theorem one_gap (ha : 6 ≤ a) : 2*a-1 ∈ spectrum (a+1) := by
  rcases Nat.even_or_odd a with he|ho
  · obtain ⟨g,hg,hr⟩ := even_generator (by omega) he
    have hf : Choice a id := fun _ _ => Or.inl rfl
    exact hf.realize hg hr (by omega) (fun _ _ => rfl) (by omega)
      (fun _ hj => identity_hit (by omega) he hj)
  obtain ⟨g,hg,hr⟩ := winding_generator (by omega) ho
  have ha' : 7 ≤ a := by rw [Nat.odd_iff] at ho; omega
  refine (switch_choice a).realize hg hr (by omega) ?_ (by omega)
    (fun _ hj => switch_hit ha' ho hj)
  intro i hi
  rw [switch,ite_eq_right (by omega)]

end Phase

end Directions
