/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! Nonnegative orientation codes 0,1,2 evaluate the nested side counts
entirely in natural numbers up to the last two squares. -/

variable {α : Type*} {L : List α} {f : α → ℂ} {P : Finset ℂ}

def measure (L : List α) (s : α → α → α → ℕ) : ℤ :=
  (L.map fun x => ((L.map fun y =>
    (((L.map (s x y)).sum:ℤ) - L.length)^2).sum)^2).sum

theorem signed_sum (L : List α) (s : α → ℕ) (g : α → ℤ)
    (h : ∀ x ∈ L, (s x:ℤ)-1 = g x) :
    ((L.map s).sum:ℤ) - L.length = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have he := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem measure_eq (h : Enumerates L f P) (s : α → α → α → ℕ)
    (he : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      (s x y z:ℤ)-1 = orient (f x) (f y) (f z)) :
    measure L s = score P := by
  unfold measure score
  rw [h.sum (fun a => (∑ b : P, (∑ c : P, orient a b c)^2)^2)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg (fun x : ℤ => x^2)
  rw [h.sum (fun b => (∑ c : P, orient (f a) b c)^2)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  apply congrArg (fun x : ℤ => x^2)
  rw [h.sum (orient (f a) (f b))]
  exact signed_sum _ _ _ (he a ha b hb)

def signed (d : ℕ) (p q r : V) := (1 + p.sturn d q r).toNat

theorem exact_score {d : ℕ} {S : List V}
    (h : Enumerates S (V.eval d) P) (hg : S.all V.good = true) :
    measure S (signed d) = score P := by
  refine measure_eq h _ ?_
  intro x hx y hy z hz
  rw [List.all_eq_true] at hg
  rw [signed,V.sturn_eq d (hg _ hx) (hg _ hy) (hg _ hz),orient]
  unfold signReal
  split_ifs <;> decide

abbrev Pair := ℕ × ℕ

def side (a b c : Pair) : ℕ :=
  let n := a.1*b.2+b.1*c.2+c.1*a.2
  let m := a.2*b.1+b.2*c.1+c.2*a.1
  if n=m then 1 else if n<m then 0 else 2

def readPair (p : Pair) : ℂ := ⟨((p.1:ℝ)-500)/30,((p.2:ℝ)-500)/30⟩

theorem side_sound (a b c : Pair) :
    (side a b c:ℤ)-1 = orient (readPair a) (readPair b) (readPair c) := by
  let x := a.1*b.2+b.1*c.2+c.1*a.2
  let y := a.2*b.1+b.2*c.1+c.2*a.1
  have he : turn (readPair a) (readPair b) (readPair c) = ((x:ℝ)-y)/900 := by
    simp only [turn,det,readPair,Complex.sub_re,Complex.sub_im,x,y,Nat.cast_add,Nat.cast_mul]
    ring
  change (↑(if x=y then 1 else if x<y then 0 else 2 : ℕ) : ℤ) - 1 = _
  rw [orient,he]
  rcases lt_trichotomy x y with h|h|h
  · rw [ite_eq_right h.ne,ite_eq_left h]
    have hn := signReal_neg.mpr (div_neg_of_neg_of_pos
      (sub_neg.mpr (show (x:ℝ)<y by exact_mod_cast h)) (by norm_num : (0:ℝ)<900))
    rw [hn]
    decide
  · rw [ite_eq_left h,h,sub_self,zero_div,signReal_zero.mpr rfl]
    decide
  rw [ite_eq_right h.ne',ite_eq_right h.not_gt]
  have hn := signReal_pos.mpr (div_pos
    (sub_pos.mpr (show (y:ℝ)<x by exact_mod_cast h)) (by norm_num : (0:ℝ)<900))
  rw [hn]
  decide

def exactPair (v : V) (p : Pair) : Bool :=
  v.good && v.xb == 0 && v.yb == 0 &&
    30*v.xa == v.den*((p.1:ℤ)-500) && 30*v.ya == v.den*((p.2:ℤ)-500)

theorem exactPair_sound {v : V} {p : Pair} (d : ℕ) (h : exactPair v p = true) :
    v.eval d = readPair p := by
  simp only [exactPair,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hg,hx⟩,hy⟩,ha⟩,hb⟩ := h
  have hd := V.den_ne hg
  have ha' : 30*(v.xa:ℝ) = v.den*((p.1:ℝ)-500) := by exact_mod_cast ha
  have hb' : 30*(v.ya:ℝ) = v.den*((p.2:ℝ)-500) := by exact_mod_cast hb
  apply Complex.ext <;> simp only [V.eval,readPair,hx,hy,Int.cast_zero,zero_mul,add_zero]
  · field_simp
    linarith only [ha']
  field_simp
  linarith only [hb']

def scaled : List V → List Pair → Bool
  | [], [] => true
  | v::S, p::L => exactPair v p && scaled S L
  | _, _ => false

theorem scaled_sound {S : List V} {T : List Pair} (d : ℕ) (h : scaled S T = true) :
    S.map (V.eval d) = T.map readPair := by
  induction S generalizing T with
  | nil => cases T <;> simp_all [scaled]
  | cons v S ih =>
    cases T with
    | nil => contradiction
    | cons p T =>
      rw [scaled,Bool.and_eq_true] at h
      rw [List.map_cons,List.map_cons,exactPair_sound d h.1,ih h.2]

theorem scaled_score {d : ℕ} {S : List V} {T : List Pair}
    (h : Enumerates S (V.eval d) P) (hs : scaled S T = true) :
    measure T side = score P := by
  have he := scaled_sound d hs
  have ht : Enumerates T readPair P := by
    refine ⟨by rw [←he,h.image],?_⟩
    have hl := congrArg List.length he
    simp only [List.length_map] at hl
    exact hl.symm.trans h.card
  exact measure_eq ht side (fun x _ y _ z _ => side_sound x y z)

end OrderTypes

end Directions.Critical
