module

public import Directions.NearMinimum.LinearPrincipal
public import Directions.Occupancy.ThirdCross

/-!
# From cross directions to a product set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third
open scoped Pointwise

variable {G : Type*} [CommGroup G] [DecidableEq G] {A B S : Finset ℂ} {D n z : ℕ}

structure Parameters (S : Finset ℂ) (G : Type*) [CommGroup G] where
  point : ℂ → G
  inj : Set.InjOn point ↑S
  dir : ℂ → G
  rev : G → ℂ
  prod : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dir (code (x-y)) = point x * point y
  back : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → rev (point x * point y) = code (x-y)

def lift {K : Type*} [Field K] [DecidableEq K] (x : K) : Kˣ :=
  if h : x = 0 then 1 else Units.mk0 _ h

theorem lift_val {K : Type*} [Field K] [DecidableEq K] {x : K} (h : x ≠ 0) :
    ↑(lift x) = x := by simp [lift,h]

def circle (hs : ∀ x ∈ S, ‖x‖ = 1) : Parameters S ℂˣ where
  point := lift
  inj := by
    intro x hx y hy he
    have h := congrArg (Units.val (α := ℂ)) he
    rwa [lift_val (unit_ne (hs _ hx)),lift_val (unit_ne (hs _ hy))] at h
  dir := fun d => lift (-d)
  rev := fun z => -↑z
  prod := by
    intro x hx y hy hn
    have h₁ := unit_ne (hs _ hx)
    have h₂ := unit_ne (hs _ hy)
    apply Units.ext
    rw [code_chord (hs _ hx) (hs _ hy) hn,neg_neg,lift_val (mul_ne_zero h₁ h₂),
      Units.val_mul,lift_val h₁,lift_val h₂]
  back := by
    intro x hx y hy hn
    rw [code_chord (hs _ hx) (hs _ hy) hn,Units.val_mul,
      lift_val (unit_ne (hs _ hx)),lift_val (unit_ne (hs _ hy))]

def para (hs : ∀ x ∈ S, Par x) : Parameters S (Multiplicative ℝ) where
  point := fun x => Multiplicative.ofAdd x.re
  inj := fun _ hx _ hy he => (hs _ hx).eq (hs _ hy) (Multiplicative.ofAdd.injective he)
  dir := fun d => Multiplicative.ofAdd (chart d)
  rev := fun z => wrap z.toAdd
  prod := by
    intro x hx y hy hn
    rw [(hs _ hx).slope (hs _ hy) hn]
    rfl
  back := by
    intro x hx y hy hn
    change wrap (x.re+y.re) = _
    rw [←(hs _ hx).slope (hs _ hy) hn]
    exact wrap_chart (code_norm (sub_ne_zero.mpr hn)) (fun he =>
      (hs _ hx).re_ne (hs _ hy) hn (sub_eq_zero.mp
        ((code_eq_neg_one_iff (sub_ne_zero.mpr hn)).mp he)))

def hyper (hs : ∀ x ∈ S, Hyp x) : Parameters S ℝˣ where
  point := fun x => lift x.re
  inj := by
    intro x hx y hy he
    have h := congrArg (Units.val (α := ℝ)) he
    rw [lift_val (hs _ hx).re_ne_zero,lift_val (hs _ hy).re_ne_zero] at h
    exact (hs _ hx).eq (hs _ hy) h
  dir := fun d => lift (chart (-d))
  rev := fun z => -wrap ↑z
  prod := by
    intro x hx y hy hn
    have h₁ := (hs _ hx).re_ne_zero
    have h₂ := (hs _ hy).re_ne_zero
    apply Units.ext
    rw [(hs _ hx).slope (hs _ hy) hn,lift_val (mul_ne_zero h₁ h₂),
      Units.val_mul,lift_val h₁,lift_val h₂]
  back := by
    intro x hx y hy hn
    have ht : (x-y).im ≠ 0 := sub_ne_zero.mpr fun h => hn ((hs _ hx).eq_of_im (hs _ hy) h)
    rw [Units.val_mul,lift_val (hs _ hx).re_ne_zero,lift_val (hs _ hy).re_ne_zero,
      ←(hs _ hx).slope (hs _ hy) hn,chart_inverse_slope ht]
    have he := wrap_slope (show ((x-y)*I).re ≠ 0 by rwa [mul_I_re,neg_ne_zero])
    rw [mul_I_im,mul_I_re,div_neg,←neg_div,code_mul,code_unit norm_I,I_sq,mul_neg_one] at he
    rw [he,neg_neg]


theorem Parameters.full (p : Parameters S G) (ha : A ⊆ S) (hb : B ⊆ S) :
    (A.image p.point * B.image p.point).card ≤ (crossCodes A B).card+A.card := by
  have hs : A.image p.point * B.image p.point ⊆
      (crossCodes A B).image p.dir ∪ A.image (fun x => p.point x*p.point x) := by
    intro d hd
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_mul.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
    by_cases he : x = y
    · subst y
      exact mem_union_right _ (mem_image_of_mem (fun x => p.point x*p.point x) hx)
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_cross.mpr ⟨x,hx,y,hy,he,rfl⟩,
      p.prod x (ha hx) y (hb hy) he⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

theorem Parameters.self (p : Parameters S G) (ha : A ⊆ S) :
    (codes A).card ≤ (A.image p.point * A.image p.point).card := by
  apply le_trans _ (card_image_le (f := p.rev))
  apply card_le_card
  intro d hd
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hd
  exact mem_image.mpr ⟨_,mul_mem_mul (mem_image_of_mem p.point hx) (mem_image_of_mem p.point hy),
    p.back x (ha hx) y (ha hy) hn⟩

theorem two_copies {T : Finset G} (ht : T.Nonempty) (U : Finset G) :
    (U*U).card*T.card ≤ (T*U).card^2 := by
  have h := pluennecke_ruzsa_inequality_pow_mul ht U 2
  rw [pow_two U] at h
  have hp : 0 < (T.card : ℚ≥0) := Nat.cast_pos.mpr (card_pos.mpr ht)
  have hh : (↑(U*U).card : ℚ≥0)*T.card ≤ (↑(T*U).card : ℚ≥0)^2 := by
    apply (mul_le_mul_of_nonneg_right h hp.le).trans_eq
    rw [div_pow,mul_assoc,←pow_two,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast hh

theorem Parameters.double (p : Parameters S G) (ha : A ⊆ S) (hb : B ⊆ S)
    (hn : A.Nonempty) :
    (codes B).card*A.card ≤ ((crossCodes A B).card+A.card)^2 := by
  have h := two_copies (hn.image p.point) (B.image p.point)
  rw [card_image_of_injOn (p.inj.mono (coe_subset.mpr ha))] at h
  exact (Nat.mul_le_mul_right _ (p.self hb)).trans (h.trans (Nat.pow_le_pow_left (p.full ha hb) _))

theorem swap (A B : Finset ℂ) : crossCodes A B = crossCodes B A := by
  ext d
  simp only [mem_cross]
  constructor <;> rintro ⟨x,hx,y,hy,hn,rfl⟩ <;> exact ⟨_,hy,_,hx,hn.symm,code_sub_swap ..⟩

theorem lower (hg : General (A ∪ B)) (hn : B.Nonempty) :
    A.card ≤ (crossCodes A B).card+1 := by
  obtain ⟨p,hp⟩ := hn
  have hs : (A.erase p).image (fan p) ⊆ crossCodes A B := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_cross.mpr ⟨_,hx,_,hp,hne,rfl⟩
  have := card_le_card hs
  rw [card_image_of_injOn (hg.fan_injective (mem_union_right _ hp)
    ((erase_subset ..).trans subset_union_left) (notMem_erase _ _)),card_erase_eq_ite] at this
  split at this <;> omega


theorem product_bound {a c : ℕ} (hd : 2 ≤ D) (hn : 6 ≤ n) (ha : 2*n ≤ 3*a)
    (hz : a ≤ z+1) (hm : z ≤ D*n) (hc : c*a ≤ (z+a)^2) : 2*c ≤ 7*D*z := by
  have h₁ : 2*z ≤ 3*D*a := by linarith only [hm,Nat.mul_le_mul_left D ha]
  have h₂ : 2*a ≤ 3*z := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
  linarith only [hc,Nat.mul_le_mul_right z h₁,Nat.mul_le_mul_right a h₂,
    Nat.mul_le_mul_right (z*a) hd,Nat.zero_le (z*a)]

theorem Parameters.bound (p : Parameters (A ∪ B) G) (hg : General (A ∪ B))
    (hd : 2 ≤ D) (hn : 6 ≤ n)
    (ha : 2*n ≤ 3*A.card) (hb : 2*n ≤ 3*B.card) (hm : (crossCodes A B).card ≤ D*n) :
    (codes (A ∪ B)).card ≤ 8*D*(crossCodes A B).card := by
  have ha' : A.Nonempty := card_pos.mp (by omega)
  have hb' : B.Nonempty := card_pos.mp (by omega)
  have h₁ := product_bound hd hn ha (lower hg hb') hm
    (p.double subset_union_left subset_union_right ha')
  have h₂ := p.double subset_union_right subset_union_left hb'
  rw [swap B A] at h₂
  have h₃ := lower (show General (B ∪ A) by rwa [union_comm]) ha'
  rw [swap B A] at h₃
  have h₄ := product_bound hd hn hb h₃ hm h₂
  have hs : codes (A ∪ B) ⊆ codes A ∪ codes B ∪ crossCodes A B := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact mem_union_left _ (mem_union_left _ (code_sub_mem hx hy hne))
    · exact mem_union_right _ (mem_cross.mpr ⟨_,hx,_,hy,hne,rfl⟩)
    · exact mem_union_right _ (mem_cross.mpr ⟨_,hy,_,hx,hne.symm,code_sub_swap ..⟩)
    exact mem_union_left _ (mem_union_right _ (code_sub_mem hx hy hne))
  have h := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (le_refl _)))
  linarith only [h,h₁,h₄,Nat.mul_le_mul_right (crossCodes A B).card hd,
    Nat.zero_le (crossCodes A B).card]

theorem bound {f : ℂ → Prop} (hf : Standard f) (hu : ∀ x ∈ A ∪ B, f x)
    (hd : 2 ≤ D) (hn : 6 ≤ n)
    (ha : 2*n ≤ 3*A.card) (hb : 2*n ≤ 3*B.card) (hm : (crossCodes A B).card ≤ D*n) :
    (codes (A ∪ B)).card ≤ 8*D*(crossCodes A B).card := by
  have hg := hf.general hu
  rcases hf with rfl|rfl|rfl
  · exact (circle hu).bound hg hd hn ha hb hm
  · exact (para hu).bound hg hd hn ha hb hm
  exact (hyper hu).bound hg hd hn ha hb hm

end Duo

end Directions
