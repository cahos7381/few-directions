/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Tag
public import Fourteen.Finite
public import Fourteen.Encode

/-!
# From complex matches to the modular intersection count
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

open _root_.Fourteen.Torsion

theorem shadow_eq (L : List ℕ) (a b c : ℕ) :
    shadow L a b c = encode (L.map (key a b c)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,encode,shadow,List.foldr_cons] at *
    rw [ih]

set_option maxHeartbeats 5000000 in
theorem distinct_keys (i : Fin 5) (r : Fin 4) (hr : r ≠ 0) :
    ((nums i).map (key (pin i r) (rev (pin i r)) (mate i r))).Nodup := by
  fin_cases i <;> fin_cases r <;> first | exact (hr rfl).elim | decide +kernel

variable {F : Form} {w : ℂ} {i j : Fin 5} {r : Fin 4} {a b c t x y z v : ℕ}

theorem key_preserved (hw : IsPrimitiveRoot w 60) (hf : F.Proper)
    (ha : F.Holds (w^a) (w^x)) (hb : F.Holds (w^b) (w^y))
    (hc : F.Holds (w^c) (w^z)) (ht : F.Holds (w^t) (w^v))
    (hbc : b ≠ c) (hyz : y ≠ z)
    (ha' : a<60) (hb' : b<60) (hc' : c<60) (ht' : t<60)
    (hx' : x<60) (hy' : y<60) (hz' : z<60) (hv' : v<60) :
    key a b c t = key x y z v := by
  have he : a=t ↔ x=v := by
    constructor
    · rintro rfl
      exact hw.pow_inj hx' hv' (hf.unique ha ht)
    rintro rfl
    exact hw.pow_inj ha' ht' (hf.inject ha ht)
  simp only [key,he,tag_preserved hw hf ha hb hc ht hbc hyz ha' hb' hc' ht' hx' hy' hz' hv']

theorem score_bound (hr : r ≠ 0) {S : Finset ℕ} (hs : S ⊆ labels i)
    (he : ∀ t ∈ S, ∃ v ∈ labels j,
      key (pin i r) (rev (pin i r)) (mate i r) t = key x y z v) :
    S.card ≤ score i (pin i r) (rev (pin i r)) (mate i r) (shadow (nums j) x y z) := by
  let m := shadow (nums j) x y z
  let f := key (pin i r) (rev (pin i r)) (mate i r)
  let p : ℕ → Bool := fun t => m.testBit (4*t)
  have h₁ : S ⊆ ((nums i).filter (fun t => p (f t))).toFinset := by
    intro t ht
    obtain ⟨v,hv,h⟩ := he _ ht
    rw [List.toFinset_filter,nums_ok]
    refine mem_filter.mpr ⟨hs ht,?_⟩
    change m.testBit (4*f t) = true
    rw [show m = _ from shadow_eq (nums j) x y z,encoded]
    exact List.mem_map.mpr ⟨v,by simpa only [← List.mem_toFinset,nums_ok] using hv,h.symm⟩
  have h₂ : ((nums i).filter (fun t => p (f t))).length < 15 :=
    lt_of_le_of_lt (List.length_filter_le ..) (by fin_cases i <;> decide)
  have h₃ := (card_le_card h₁).trans (List.toFinset_card_le _)
  rw [score,shadow_eq (nums i), encoded_count (distinct_keys i r hr)]
  change _ ≤ ((nums i).map f).countP p % 15
  rw [List.countP_map,Function.comp_def,List.countP_eq_length_filter,Nat.mod_eq_of_lt h₂]
  exact h₃

end Fourteen.Packing
