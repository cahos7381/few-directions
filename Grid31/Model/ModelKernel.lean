/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Model.ModelUnique

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Model

variable {N : ℕ} {T : Points}

abbrev Word (N : ℕ) := Fin 6 → Fin (N^16+1)

def score (u : Word N) (x y : ℕ) : ℕ :=
  (u 0).val*x^2 + (u 1).val*x*y + (u 2).val*y^2 + (u 3).val*x + (u 4).val*y + (u 5).val

theorem score_lt (hn : 7 ≤ N) (u : Word N) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) :
    score u x y < 7*N^18 := by
  have hn' : 0 < N := by omega
  have h (i : Fin 6) : (u i).val ≤ N^16 := Nat.le_of_lt_succ (u i).isLt
  have h' (i : Fin 6) {a : ℕ} (ha : a ≤ N) : (u i).val*a ≤ N^18 := by
    calc
      _ ≤ N^16*N := Nat.mul_le_mul (h _) ha
      _ = N^17 := (pow_succ _ _).symm
      _ ≤ N^18 := Nat.pow_le_pow_right hn' (by decide)
  have h'' (i : Fin 6) {a : ℕ} (ha : a ≤ N^2) : (u i).val*a ≤ N^18 :=
    (Nat.mul_le_mul (h _) ha).trans_eq (pow_add N 16 2).symm
  have h0 := h'' 0 (Nat.pow_le_pow_left hx 2)
  have h1 := h'' 1 ((Nat.mul_le_mul hx hy).trans_eq (sq _).symm)
  have h2 := h'' 2 (Nat.pow_le_pow_left hy 2)
  have h3 := h' 3 hx
  have h4 := h' 4 hy
  have h5 := (h 5).trans (Nat.pow_le_pow_right hn' (show 16 ≤ 18 by decide))
  have hp := pow_pos hn' 18
  unfold score
  rw [mul_assoc (u 1).val]
  omega

def encode (hn : 7 ≤ N) (ht : Inside N T) (u : Word N) (p : ↥T) : Fin (7*N^18) :=
  ⟨score u p.val.1.natAbs p.val.2.natAbs, by
    obtain ⟨a,b,c,d⟩ := ht _ p.property
    exact score_lt hn u (by omega) (by omega)⟩

theorem collide (hn : 7 ≤ N) (ht : Inside N T) (hc : T.card = 5) :
    ∃ u v, encode hn ht u = encode hn ht v ∧ u ≠ v := by
  have h : ¬Function.Injective (encode hn ht) := by
    intro hi
    have hh := Fintype.card_le_of_injective _ hi
    unfold Word at hh
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,hc,
        Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hh
    apply (not_le_of_gt _ hh)
    calc
      _ ≤ (N*N^18)^5 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) 5
      _ = N^95 := by rw [← pow_succ',← pow_mul]
      _ < N^96 := Nat.pow_lt_pow_right (by omega) (by decide)
      _ = (N^16)^6 := pow_mul _ 16 6
      _ ≤ (N^16+1)^6 := Nat.pow_le_pow_left (by omega) 6
  unfold Function.Injective at h
  push Not at h
  exact h

def diff (u v : Word N) : Vec ℤ := fun i => ((u i).val:ℤ) - (v i).val

theorem small_kernel (hn : 7 ≤ N) (ht : Inside N T) (hc : T.card = 5) :
    ∃ v : Vec ℤ, v ≠ 0 ∧ (∀ i, (v i).natAbs ≤ N^16) ∧ Lies (form v) T := by
  obtain ⟨u,v,he,hnv⟩ := collide hn ht hc
  refine ⟨diff u v,?_,?_,?_⟩
  · intro e
    apply hnv
    funext i
    apply Fin.ext
    have h : ((u i).val:ℤ) - (v i).val = 0 := congrFun e i
    omega
  · intro i
    have h := (u i).isLt
    have h' := (v i).isLt
    unfold diff
    omega
  intro p hp
  have h : score u p.1.natAbs p.2.natAbs = score v p.1.natAbs p.2.natAbs :=
    congrArg Fin.val (congrFun he ⟨p,hp⟩)
  have h' := congrArg (fun x : ℕ => (x:ℤ)) h
  obtain ⟨a,_,b,_⟩ := ht _ hp
  dsimp only [score] at h'
  push_cast at h'
  rw [abs_of_nonneg a, abs_of_nonneg b] at h'
  dsimp only [form,Form.val,diff]
  linear_combination h'

end Model

end Directions.Grid
