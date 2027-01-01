/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalClear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Integer shifts at five almost-invariant homotheties. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

def dilate (c t x : ℝ) := c + (x-c)/t

theorem dilate_compose (c t u x : ℝ) :
    dilate c t (dilate c u x) = dilate c (u*t) x := by
  simp [dilate,div_div]

theorem dilate_lt (hu : 0 < u) (hv : 0 < v) :
    dilate c u x < dilate c v x ↔ (x-c)*v < (x-c)*u := by
  unfold dilate
  rw [add_lt_add_iff_left,div_lt_div_iff₀ hu hv]

theorem shifts_impossible (s : ℕ → ℤ) (hs : s 0 = 0) (he : |s 4| ≤ 8)
    (hm : (∀ i < 4, s i < s (i+1)) ∨ (∀ i < 4, s (i+1) < s i))
    (hv : (∀ i < 3, s i + s (i+2) < 2 * s (i+1)) ∨
      (∀ i < 3, 2 * s (i+1) < s i + s (i+2))) : False := by
  rw [abs_le] at he
  rcases hm with h|h <;>
    have h₁ := h 0 (by decide) <;>
    have h₂ := h 1 (by decide) <;>
    have h₃ := h 2 (by decide) <;>
    have h₄ := h 3 (by decide) <;>
    rcases hv with g|g <;>
    have g₁ := g 0 (by decide) <;>
    have g₂ := g 1 (by decide) <;>
    have g₃ := g 2 (by decide) <;>
    norm_num at h₁ h₂ h₃ h₄ g₁ g₂ g₃ <;>
    omega

theorem dilation_stop {t : ℕ → ℝ} (ha : 10000 ≤ A.card)
    (hp : ∀ i < 5, 0 < t i)
    (hm : (∀ i < 4, t i < t (i+1)) ∨ (∀ i < 4, t (i+1) < t i))
    (hv : ∀ i < 3, t i * t (i+2) < t (i+1) * t (i+1))
    (hg : ∀ i < 5, Almost A (2*i) (dilate c (t i))) : False := by
  let f (i : ℕ) := dilate c (t i)
  let S := (range 5).image f
  have hs : S.card ≤ 5 := card_image_le.trans (by rw [card_range])
  have hf (i : ℕ) (hi : i < 5) : Almost A 9 (f i) := (hg i hi).relax (by omega)
  have good : ∃ x ∈ A, x ≠ c ∧ ∀ i < 5, Clear A (f i) x := by
    have hc (g : ℝ → ℝ) (hg : g ∈ S) : Almost A 9 g := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      exact hf i (mem_range.mp hi)
    obtain ⟨x,hx,y,hy,hxy,h₁,h₂⟩ := clear_pair ha hs hc
    have hi (i : ℕ) (h : i < 5) : f i ∈ S := mem_image_of_mem f (mem_range.mpr h)
    by_cases hx' : x = c
    · exact ⟨y,hy,fun he => hxy (hx'.trans he.symm),fun i h => h₂ _ (hi i h)⟩
    exact ⟨x,hx,hx',fun i h => h₁ _ (hi i h)⟩
  obtain ⟨x,hx,hne,hc⟩ := good
  let s (i : ℕ) := shift A (f i) x
  have h₀ : s 0 = 0 := by
    have he : |s 0| ≤ ((2 * (0:ℕ):ℕ):ℤ) := (hg 0 (by decide)).bounded x
    rw [abs_le] at he
    omega
  have h₄ : |s 4| ≤ 8 := (hg 4 (by decide)).bounded x
  apply shifts_impossible s h₀ h₄
  · have hc' (i j : ℕ) (hi : i < 5) (hj : j < 5)
        (he : (x-c)*t j < (x-c)*t i) : s i < s j := by
      have hl := (idx_iff ((hc i hi).apply hx) ((hc j hj).apply hx)).mpr
        ((dilate_lt (hp i hi) (hp j hj)).mpr he)
      unfold s shift
      omega
    rcases (sub_ne_zero.mpr hne).lt_or_gt with hn|hn
    · rcases hm with h|h
      · exact Or.inl fun i hi => hc' i (i+1) (by omega) (by omega)
          (mul_lt_mul_of_neg_left (h i hi) hn)
      exact Or.inr fun i hi => hc' (i+1) i (by omega) (by omega)
        (mul_lt_mul_of_neg_left (h i hi) hn)
    rcases hm with h|h
    · exact Or.inr fun i hi => hc' (i+1) i (by omega) (by omega)
        (mul_lt_mul_of_pos_left (h i hi) hn)
    exact Or.inl fun i hi => hc' i (i+1) (by omega) (by omega)
      (mul_lt_mul_of_pos_left (h i hi) hn)
  have cmp (i j k l : ℕ) (hi : i < 5) (hj : j < 5) (hk : k < 5) (hl : l < 5)
      (he : (x-c)*(t k*t l) < (x-c)*(t i*t j)) : s i + s j < s k + s l := by
    obtain ⟨h₁,e₁⟩ := (hc j hj).compose hx (hf j hj) (hc i hi) (hf i hi)
    obtain ⟨h₂,e₂⟩ := (hc l hl).compose hx (hf l hl) (hc k hk) (hf k hk)
    have hh : f j (f i x) < f l (f k x) := by
      unfold f
      rw [dilate_compose,dilate_compose]
      exact (dilate_lt (mul_pos (hp i hi) (hp j hj)) (mul_pos (hp k hk) (hp l hl))).mpr he
    have := (idx_iff h₁ h₂).mpr hh
    unfold s
    omega
  rcases (sub_ne_zero.mpr hne).lt_or_gt with hn|hn
  · left
    intro i hi
    rw [two_mul]
    exact cmp i (i+2) (i+1) (i+1) (by omega) (by omega) (by omega) (by omega)
      (mul_lt_mul_of_neg_left (hv i hi) hn)
  right
  intro i hi
  rw [two_mul]
  exact cmp (i+1) (i+1) i (i+2) (by omega) (by omega) (by omega) (by omega)
    (mul_lt_mul_of_pos_left (hv i hi) hn)

def pull (b h a : ℝ) := a/h - b

theorem pull_mono (b : ℝ) (hh : 0 < x) : StrictMono (pull b x) :=
  fun _ _ h => sub_lt_sub_right ((div_lt_div_iff_of_pos_right hh).mpr h) _

theorem pull_inject (ha : 10000 ≤ A.card) (hb : b ≠ 0)
    (hu : 0 < u) (hv : 0 < v) (hf : Almost A 9 (pull b u)) (hg : Almost A 9 (pull b v)) :
    u = v := by
  obtain ⟨x,_,h⟩ := commute_at ha hf hg
  unfold pull at h
  apply mul_left_cancel₀ hb
  field_simp at h
  linarith

theorem height_constant {d l : ℝ} (ha : 10000 ≤ A.card)
    (hp : ∀ i : ℕ, i < 5 → 0 < 1+i*l)
    (hf : ∀ i : ℕ, i < 5 → Almost A (2*i) (pull (i*d/(1+i*l)) (1+i*l))) :
    l = 0 := by
  by_contra hl
  apply dilation_stop (c:=-d/l) ha hp
  · rcases Ne.lt_or_gt hl with hh|hh
    · right
      intro i _
      push_cast
      linarith
    left
    intro i _
    push_cast
    linarith
  · intro i _
    push_cast
    nlinarith [sq_pos_of_ne_zero hl]
  intro i hi
  have he : dilate (-d/l) (1+i*l) = pull (i*d/(1+i*l)) (1+i*l) := by
    funext x
    unfold dilate pull
    apply mul_right_cancel₀ (hp i hi).ne'
    rw [add_mul,div_mul_cancel₀ _ (hp i hi).ne',sub_mul,div_mul_cancel₀ _ (hp i hi).ne',
        div_mul_cancel₀ _ (hp i hi).ne']
    field_simp
    ring
  rw [he]
  exact hf i hi

end Directions.Critical
