module

public import Addenda.Configurations.StepLimit

/-!
# A regular polygon with equally spaced points on one radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B X T : Finset ℂ} {p q x y u v z c t : ℂ} {n D h m k : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

def site (k j : ℕ) : ℂ := (j : ℂ) / ((k:ℂ)+1)

def post (k j : ℕ) := site k (j+1)

def spoke (k : ℕ) := (range k).image (post k)

def marked (A : Finset ℂ) (k : ℕ) := A ∪ spoke k

def reverseCap (P : Finset ℂ) := negs (insert 0 (P.erase 1))

theorem site_inj (k : ℕ) : Function.Injective (site k) := by
  intro i j he
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  exact_mod_cast (div_left_inj₀ hn).mp he

theorem post_inj (k : ℕ) : Function.Injective (post k) :=
  fun _ _ he => Nat.succ.inj (site_inj k he)

theorem spoke_card (k : ℕ) : (spoke k).card = k := by
  rw [spoke,card_image_of_injective _ (post_inj k),card_range]

theorem site_norm (k i : ℕ) : ‖site k i‖ = (i:ℝ)/((k:ℝ)+1) := by
  rw [site, norm_div, norm_natCast, ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]

theorem site_one (k : ℕ) : site k (k+1) = 1 := by
  rw [site,Nat.cast_add_one,div_self (by exact_mod_cast (Nat.succ_ne_zero k))]

theorem spoke_info (hx : x ∈ spoke k) : ‖x‖ < 1 ∧ 0 < x.re ∧ conj x = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hi
  unfold post
  refine ⟨?_,?_,?_⟩
  · rw [site_norm,div_lt_one (by positivity),Nat.cast_add_one]
    exact add_lt_add_left (by exact_mod_cast h) _
  · have he : site k (i+1) = (((i:ℝ)+1)/((k:ℝ)+1) : ℝ) := by simp [site]
    rw [he,ofReal_re]
    positivity
  simp [site]

theorem reverse_mem : x ∈ reverseCap P ↔ -x = 0 ∨ (-x ≠ 1 ∧ -x ∈ P) := by
  rw [reverseCap,mem_negs,mem_insert,mem_erase]

theorem reverse_size (h₀ : 0 ∉ P) (h₁ : 1 ∈ P) : (reverseCap P).card = P.card := by
  rw [reverseCap,negs_size,card_insert_of_notMem (fun h => h₀ (mem_erase.mp h).2),
    card_erase_add_one h₁]

theorem reverse_mid (h₀ : 0 ∉ P) (h₁ : 1 ∈ P) :
    (P ∩ negs (reverseCap P)).card + 1 = P.card := by
  have he : P ∩ negs (reverseCap P) = P.erase 1 := by
    ext x
    rw [mem_inter,mem_negs,reverse_mem,neg_neg,mem_erase]
    constructor
    · rintro ⟨hp,rfl|hv⟩
      · exact (h₀ hp).elim
      exact hv
    exact fun h => ⟨h.2,.inr h⟩
  rw [he,card_erase_add_one h₁]


structure Sector (A : Finset ℂ) (h : ℕ) : Prop where
  pos : 0 < h
  odd : Odd h
  sub : A ⊆ roots h
  first : 1 ∈ A
  clear : ∀ x ∈ A.erase 1, x^6 ≠ 1
  dense : h+4 < 2*A.card

theorem Sector.norm (a : Sector A h) (hx : x ∈ A) : ‖x‖ = 1 :=
  roots_unit a.pos (a.sub hx)

theorem Sector.size (a : Sector A h) : (marked A k).card = A.card+k := by
  have hd : Disjoint A (spoke k) := disjoint_left.mpr
    (fun _ ht hs => (spoke_info hs).1.ne (a.norm ht))
  rw [marked,card_union_of_disjoint hd,spoke_card]

theorem Sector.one (a : Sector A h) : 1 ∈ marked A k :=
  mem_union_left _ a.first

theorem Sector.zero (a : Sector A h) : 0 ∉ marked A k := by
  intro hz
  rcases mem_union.mp hz with hz|hz
  · exact unit_ne (a.norm hz) rfl
  simpa using (spoke_info hz).2.1

theorem Sector.free (a : Sector A h) (hx : x ∈ marked A k) :
    -x ∉ marked A k := by
  intro hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact not_neg a.pos a.odd (a.sub hy) (a.sub hx) rfl
  · exact (spoke_info hy).1.ne (by rw [norm_neg,a.norm hx])
  · exact (spoke_info hx).1.ne (by simpa using a.norm hy)
  have := (spoke_info hx).2.1
  have h' := (spoke_info hy).2.1
  rw [neg_re] at h'
  linarith

theorem Sector.away (a : Sector A h) :
    Disjoint (marked A k) (reverseCap (marked A k)) := by
  refine disjoint_left.mpr ?_
  intro x hx he
  rcases reverse_mem.mp he with h|h
  · exact a.zero ((neg_eq_zero.mp h) ▸ hx)
  exact a.free hx h.2

theorem Sector.unit (a : Sector A h) : x ∈ A ↔ x ∈ marked A k ∧ ‖x‖ = 1 := by
  refine ⟨fun ht => ⟨mem_union_left _ ht,a.norm ht⟩,fun ⟨hx,he⟩ => ?_⟩
  exact (mem_union.mp hx).resolve_right (fun h => (spoke_info h).1.ne he)

theorem Sector.circle (a : Sector A h) (x : ℂ) :
    x ∈ rim A (A.erase 1) ↔
      x ∈ marked A k ∪ reverseCap (marked A k) ∧ ‖x‖ = 1 := by
  change x ∈ A ∪ negs (A.erase 1) ↔ _
  rw [mem_union,mem_negs,mem_erase,mem_union,reverse_mem,
    a.unit (k := k) (x := x),a.unit (x := -x) (k := k),norm_neg]
  have ha : -x = 0 → ‖x‖ ≠ 1 := by
    intro e
    simp [neg_eq_zero.mp e]
  tauto

theorem Sector.defect (a : Sector A h) (hl : k+4 ≤ A.card) :
    let P := marked A k
    let Q := reverseCap P
    ∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*k+1) = (P ∪ Q).card ∧
      ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card := by
  let S := rim A (A.erase 1)
  have he := a.circle (k := k)
  have hs : S ⊆ marked A k ∪ reverseCap (marked A k) :=
    fun x hx => ((he x).mp hx).1
  have hz : S.card+1 = 2*A.card := by
    unfold S
    rw [rim_size a.pos a.odd a.sub ((erase_subset ..).trans a.sub),add_assoc,
      card_erase_add_one a.first,two_mul]
  have hu : (marked A k ∪ reverseCap (marked A k)).card = 2*(A.card+k) := by
    rw [card_union_of_disjoint a.away,reverse_size a.zero a.one,a.size,two_mul]
  have hc := unique_circle he (by change _ ≤ 2*S.card;omega)
  refine ⟨S,hs,?_,by omega,?_⟩
  · exact OnEllipse.onConic ⟨AffineEquiv.refl ℝ ℂ,fun x hx => ((he x).mp hx).2⟩
  intro U hU hq
  by_contra! ht
  exact ht.ne (congrArg Finset.card (hc U hU ht.le hq)).symm

end Duo

end Directions
