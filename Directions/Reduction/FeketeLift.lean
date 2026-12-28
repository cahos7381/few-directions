module

public import Directions.Reduction.FeketeScales

/-!
# Hankel estimates indexed by the actual point sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}


variable {D ε b : ℝ}

def room (D : ℝ) (n : ℕ) := (((n:ℝ) * (D^n)^3)^2)*(2*n)
def loss (D : ℝ) (n l k r : ℕ) (b : ℝ) :=
  (2:ℝ) ^ l * ((1 + (l : ℝ) * ((l * (D^n)^3) ^ 2 * b)) ^ k *
    (1 + (l : ℝ) * r) ^ l)

theorem node_card {κ : Type*} [Fintype κ] {E : κ ≃ A} (t : Finset ℂ) :
    (univ.filter fun i => node E i∈t).card ≤ t.card :=
  card_le_card_of_injOn (node E) (fun _ hi => (mem_filter.mp hi).2) node_inj.injOn

theorem lift (hn : 3≤n) (ha : A.card≤n) (h : Chosen v w A S) (he : S.card=l)
    (hc : Control n v w S D) (hs : Screened n v w A S ε) :
    ∃ Z : Matrix (Fin l) (Fin l) ℂ, (Z.rank:ℝ) ≤ 2*(ε*n) ∧ Entries Z (room D n) ∧
      score v w S / 2 ≤ ‖(hankelOn A v w l + Z).det‖ := by
  let E := (equivFinOfCardEq he).symm
  let G := Equiv.refl ↥(A \ S)
  have hl : l≤n := he ▸ (card_le_card h.sub).trans ha
  have hk : Fintype.card ↥(A \ S) ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_card sdiff_subset).trans ha
  have hd := zero_le_one.trans hc.base
  obtain ⟨t,r,htr,hr⟩ := hs
  let t' := univ.filter fun i => node E i∈t
  let r' := univ.filter fun j => node G j∈r
  have hx : ∀ i ∉ t', ∀ j ∉ r',
      ‖ratios (project v ∘ node E) (w ∘ node E) (project v ∘ node G) (w ∘ node G) i j‖
        ≤ 1 / (n : ℝ) ^ 2 := by
    intro i hi j hj
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [chosen_ratio,div_pow,one_pow,←pow_mul]
    exact hr _ (node_mem i) (fun ht => hi (mem_filter.mpr ⟨mem_univ i,ht⟩)) _
      (node_mem j) (fun ht => hj (mem_filter.mpr ⟨mem_univ j,ht⟩))
  obtain ⟨Z,hz,hb,ho⟩ := jamison_hankel_lower hn hl hk (h.matrix E G) (hc.fwd E hl)
    (by positivity) hx
  rw [chosen_modulus,split_matrix h.sub] at ho
  refine ⟨Z,?_,?_,ho⟩
  · have hq : Z.rank ≤ 2*(t.card+r.card) :=
      hz.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (node_card t) (node_card r)))
    have hp : (Z.rank:ℝ) ≤ 2*((t.card:ℝ)+r.card) := by exact_mod_cast hq
    exact hp.trans (by gcongr)
  · intro i j
    apply (hb i j).trans
    unfold room
    gcongr

theorem lift_upper {k : ℕ} {Z : Matrix (Fin l) (Fin l) ℂ}
    (ha : A.card≤n) (h : Chosen v w A S) (he : S.card=l)
    (hc : Control n v w S D) (hz : Z.rank≤k) (hb : 0≤b) (hZ : Entries Z b) :
    ‖(hankelOn A v w l + Z).det‖ ≤ score v w S * loss D n l k (A \ S).card b := by
  let E := (equivFinOfCardEq he).symm
  let G := Equiv.refl ↥(A \ S)
  have hl : l≤n := he ▸ (card_le_card h.sub).trans ha
  have hd := zero_le_one.trans hc.base
  have ht := jamison_hankel_upper (h.matrix E G) (hc.rev h E hl) (by positivity) hZ hb hz
  rw [chosen_modulus,split_matrix h.sub,Fintype.card_coe] at ht
  exact ht

end Fekete

end Directions
