/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ShortColors
public import Mathlib.Tactic.FieldSimp

/-!
# Coordinates for hyperfocused arcs of size four and six

The color classes are complete matchings. Normalize an arbitrary ordered
triangle to (0,0), (1,0), (0,1). This argument also covers infinite fields.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope

variable {F τ γ : Type*} [Field F] {J : Finset τ} {s : τ → τ → γ} {x y : τ → F}
  {a b c d e f : τ}

theorem Drawing.proper (h : Drawing J x y s) : Proper J s := by
  refine ⟨h.symm,?_⟩
  intro i hi j hj k hk he
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  by_contra hn
  exact h.triple _ hi _ hj _ hk hji.symm hki.symm hn (h.same _ hi _ hj _ hi _ hk he)

structure Frame (x y : τ → F) (a b c : τ) : Prop where
  ax : x a = 0
  ay : y a = 0
  bx : x b = 1
  by' : y b = 0
  cx : x c = 0
  cy : y c = 1

/-- The new coordinates are explicitly obtained by an invertible affine map. -/
def rebasedX (x y : τ → F) (a b c i : τ) : F :=
  area x y i a c a / area x y a b a c

def rebasedY (x y : τ → F) (a b c i : τ) : F :=
  area x y b a i a / area x y a b a c

theorem rebase_area (x y : τ → F) {a b c : τ} (h : area x y a b a c ≠ 0)
    (i j k l : τ) : area (rebasedX x y a b c) (rebasedY x y a b c) i j k l =
      area x y i j k l / area x y a b a c := by
  simp only [area,rebasedX,rebasedY] at *
  field_simp
  ring

theorem Drawing.rebased (h : Drawing J x y s) (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Drawing J (rebasedX x y a b c) (rebasedY x y a b c) s ∧
      Frame (rebasedX x y a b c) (rebasedY x y a b c) a b c := by
  have hu := h.triple _ ha _ hb _ hc hab hac hbc
  have he : area x y b a c a = area x y a b a c := by unfold area; ring
  refine ⟨⟨?_,?_,?_,h.symm⟩,?_⟩
  · intro i hi j hj hx hy
    apply h.distinct _ hi _ hj
    · apply mul_right_cancel₀ hu
      have hx' := (div_left_inj₀ hu).mp hx
      have hy' := (div_left_inj₀ hu).mp hy
      unfold area at hx' hy' ⊢
      linear_combination (x b - x a) * hx' + (x c - x a) * hy'
    · apply mul_right_cancel₀ hu
      have hx' := (div_left_inj₀ hu).mp hx
      have hy' := (div_left_inj₀ hu).mp hy
      unfold area at hx' hy' ⊢
      linear_combination (y b - y a) * hx' + (y c - y a) * hy'
  · intro i hi j hj k hk hij hik hjk
    rw [rebase_area x y hu]
    exact div_ne_zero (h.triple _ hi _ hj _ hk hij hik hjk) hu
  · intro i hi j hj k hk l hl ht
    rw [rebase_area x y hu,h.same _ hi _ hj _ hk _ hl ht,zero_div]
  · constructor
    · simp [rebasedX,area]
    · simp [rebasedY,area]
    · exact (congrArg (· / area x y a b a c) he).trans (div_self hu)
    · simp [rebasedY,area,mul_comm]
    · simp [rebasedX,area,mul_comm]
    · exact (congrArg (· / area x y a b a c) he).trans (div_self hu)

theorem Drawing.four_frame (h : Drawing J x y s) (ht : (allDirs s J).card ≤ J.card-1)
    (hj : J = {a,b,c,d}) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hf : Frame x y a b c) :
    x d = 1 ∧ y d = 1 ∧ (2:F) = 0 := by
  have ha : a ∈ J := by simp [hj]
  have hb : b ∈ J := by simp [hj]
  have hc : c ∈ J := by simp [hj]
  have hd : d ∈ J := by simp [hj]
  have h₁ := h.same _ ha _ hb _ hc _ hd (h.proper.four_pair ht hj hab hac hbc)
  have h₂ := h.same _ ha _ hc _ hb _ hd (h.proper.four_pair ht
    (show J = {a,c,b,d} by rw [hj]; ext; simp only [mem_insert,mem_singleton]; grind)
    hac hab hbc.symm)
  have h₃ := h.same _ hb _ hc _ ha _ hd (h.proper.four_pair ht
    (show J = {b,c,a,d} by rw [hj]; ext; simp only [mem_insert,mem_singleton]; grind)
    hbc hab.symm hac.symm)
  simp only [area,hf.ax,hf.ay,hf.bx,hf.by',hf.cx,hf.cy] at h₁ h₂ h₃
  constructor
  · linear_combination -h₂
  constructor
  · linear_combination h₁
  linear_combination h₂ - h₁ - h₃

theorem Drawing.six_frame (h : Drawing J x y s) (ht : (allDirs s J).card ≤ J.card-1)
    (hr : J.card = 6) (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hf : Frame x y a b c) :
    (2:F) = 0 ∧ ∃ w : F, w^2+w+1 = 0 ∧
      ∃ d e f : τ, J = {a,b,c,d,e,f} ∧ x d = w ∧ y d = 1 ∧
        x e = 1 ∧ y e = w ∧ x f = w ∧ y f = w := by
  obtain ⟨d,hd,e,he,f,hf',hj,haf,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    h.proper.six ht hr ha hb hc hab hac hbc
  have p₁ := h.same _ ha _ hb _ hc _ hd h₁
  have p₂ := h.same _ ha _ hb _ he _ hf' h₂
  have p₃ := h.same _ ha _ hc _ hb _ he h₃
  have p₄ := h.same _ ha _ hc _ hd _ hf' h₄
  have p₅ := h.same _ hb _ hc _ ha _ hf' h₅
  have p₆ := h.same _ hb _ hc _ hd _ he h₆
  have p₇ := h.same _ ha _ hd _ hb _ hf' h₇
  simp only [area,hf.ax,hf.ay,hf.bx,hf.by',hf.cx,hf.cy] at p₁ p₂ p₃ p₄ p₅ p₆ p₇
  have hy : y d = 1 := by linear_combination p₁
  have hx : x e = 1 := by linear_combination -p₃
  have he' : y e = x d := by linear_combination p₁ + p₃ - p₆
  have hx' : x f = x d := by linear_combination -p₄
  have hy' : y f = x d := by linear_combination p₂ + he'
  have h₂' : (2:F)*x d = 0 := by rw [hx',hy'] at p₅; linear_combination -p₅
  have hn : x d ≠ 0 := by
    intro hz
    exact haf (h.distinct _ ha _ hf' (hf.ax.trans (hx'.trans hz).symm)
      (hf.ay.trans (hy'.trans hz).symm))
  refine ⟨(mul_eq_zero.mp h₂').resolve_right hn,x d,?_,d,e,f,hj,rfl,hy,hx,he',hx',hy'⟩
  rw [hy,hx',hy'] at p₇
  linear_combination p₇ + h₂'

theorem Drawing.short_characteristic (h : Drawing J x y s) (ht : (allDirs s J).card ≤ J.card-1)
    (hr : J.card = 4 ∨ J.card = 6) :
    (2:F) = 0 ∧ (J.card = 6 → ∃ w : F, w^2+w+1 = 0) := by
  rcases hr with hr|hr
  · obtain ⟨a,b,c,d,hab,hac,_,hbc,_,_,hj⟩ := card_eq_four.mp hr
    obtain ⟨h',hf⟩ := h.rebased (show a ∈ J by simp [hj])
      (show b ∈ J by simp [hj]) (show c ∈ J by simp [hj]) hab hac hbc
    exact ⟨(h'.four_frame ht hj hab hac hbc hf).2.2,fun _ => by omega⟩
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (show 2 < J.card by omega)
  obtain ⟨h',hf⟩ := h.rebased ha hb hc hab hac hbc
  obtain ⟨hu,w,hw,_⟩ := h'.six_frame ht hr ha hb hc hab hac hbc hf
  exact ⟨hu,fun _ => ⟨w,hw⟩⟩

end Directions.MarkedSlope
