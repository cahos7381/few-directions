module

public import Addenda.Limits.LoomBraces

/-!
A star pattern found at a fine scale can be made the first part in
any complete multipartite pattern at an aligned coarser scale. The
lifting lemma iterates, preserving the same observer and all directions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P T U V : Finset ℂ} {D n L q b k a i j K M r t s C : ℕ}
    {x y z u v : ℂ} {A B : ℕ → ℂ → Finset ℂ} {p : ℂ → Finset ℂ → Prop}

def Frequent (P : Finset ℂ) (D K r : ℕ) (p : ℂ → Finset ℂ → Prop) :=
  ∀ A, Substars P K A → P.card^2 ≤ r*selections P (periods P.card D K) A →
    ∃ b, ∃ x ∈ P, (A b x).Nonempty ∧ p x (A b x)

def Triangular (P : Finset ℂ) (L : ℕ) (x : ℂ) (T : Finset ℂ) :=
  ∃ b, ∃ y ∈ T, ∃ z ∈ T, y ∈ star P L b x ∧ z ∈ star P L b x ∧ z ∈ star P L b y

def Adding (P : Finset ℂ) (K s k : ℕ) (p : ℂ → Finset ℂ → Prop)
    (x : ℂ) (T : Finset ℂ) :=
  ∃ b, T ⊆ star P K b x ∧ ∃ U ⊆ T, p x U ∧
    ∃ V ⊆ T, Parts P K b V s k ∧
      ∀ y ∈ U, ∀ z ∈ V, meeting P (b*K) ((b+1)*K) y z

theorem triangular_seed (hd : 2 ≤ D) (hr : 0 < r) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D → L ≤ P.card →
      Frequent P D L r (Triangular P L) := by
  obtain ⟨L,N,hl,hu⟩ := star_density hd hr
  refine ⟨L,N,hl,?_⟩
  intro P hp hn hm he hsize A hA hsel
  have h := hu P hp hn hm he 1 (by decide)
  rw [mul_one] at h
  have hh := h hsize A hA hsel
  by_contra! hne
  have hs : Isolated P L A := by
    intro b x hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,hg,hy,hz⟩ := mem_filter.mp he
    have ht := (mem_filter.mp he).2
    have hy' := hA b x hx hy
    have hz' := hA b x hx hz
    exact hne b x hx ⟨_,hy⟩ ⟨b,_,hy,_,hz,hy',hz',mem_filter.mpr
      ⟨(mem_filter.mp hz').1,ne_of_apply_ne _ ht.ne,hg⟩⟩
  rw [seams_zero hs,mul_zero] at hh
  exact (Nat.mul_pos hl (pow_pos (hl.trans_le hsize) 2)).not_ge hh

def FirstPart (P : Finset ℂ) (K b s k : ℕ) (U T : Finset ℂ) :=
  ∃ V ⊆ T, Parts P K b V s k ∧
    ∀ y ∈ U, ∀ z ∈ V, meeting P (b*K) ((b+1)*K) y z

theorem FirstPart.shrink (h : FirstPart P K b s k U T) (hu : V ⊆ U) :
    FirstPart P K b s k V T := by
  obtain ⟨S,hS,h₁,h₂⟩ := h
  exact ⟨S,hS,h₁,fun _ hx => h₂ _ (hu hx)⟩

theorem first_part (h : Parts P K b T s (k+1)) :
    ∃ U ⊆ T, K ≤ s*U.card ∧ FirstPart P K b s k U T := by
  obtain ⟨F,hF,hG⟩ := h
  let V := (range k).biUnion fun i => F (i+1)
  have hv : V ⊆ T := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    exact (hF (i+1) (by have := mem_range.mp hi;omega)).1 hy
  refine ⟨F 0,(hF 0 (by omega)).1,(hF 0 (by omega)).2,V,hv,?_,?_⟩
  · refine ⟨fun i => F (i+1),?_,?_⟩
    · exact fun i hi => ⟨fun _ hx => mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩,
        (hF (i+1) (by omega)).2⟩
    exact fun i j hij hj => hG (i+1) (j+1) (by omega) (by omega)
  intro y hy z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  exact hG 0 (i+1) (by omega) (by have := mem_range.mp hi;omega) y hy z hz

theorem first_family (hp : Regular P) (hk : 0 < K) (h : Substars P K A)
    (s k a : ℕ) :
    ∃ B, Substars P K B ∧
      (∀ b, ∀ x ∈ P, B b x ⊆ A b x ∧ ((B b x).Nonempty → FirstPart P K b s k (B b x) (A b x))) ∧
      selections P a A ≤ selections P a (noBundle P K s k A) + s*selections P a B := by
  have hv (b) (x) (hx : x ∈ P) :
      ∃ U ⊆ A b x, (U.Nonempty → FirstPart P K b s k U (A b x)) ∧
        (A b x).card ≤ (noBundle P K s k A b x).card+s*U.card := by
    unfold noBundle
    split
    · rename_i hf
      obtain ⟨U,hu,h₀,h₁⟩ := first_part hf
      have hn := (card_le_card (h b x hx)).trans (star_card hp hk hx)
      exact ⟨U,hu,fun _ => h₁,(hn.trans h₀).trans (Nat.le_add_left ..)⟩
    exact ⟨∅,empty_subset _,by simp,by simp⟩
  choose! B hB h₁ h₂ using hv
  refine ⟨B,fun b x hx => (hB b x hx).trans (h b x hx),
    fun b x hx => ⟨hB b x hx,h₁ b x hx⟩,?_⟩
  have hu (b) (_ : b ∈ range a) :
      (∑ x ∈ P, (A b x).card) ≤
        (∑ x ∈ P, (noBundle P K s k A b x).card) + s*(∑ x ∈ P, (B b x).card) := by
    have := sum_le_sum (h₂ b)
    rwa [sum_add_distrib,←mul_sum] at this
  have hm := sum_le_sum hu
  rw [sum_add_distrib,←mul_sum] at hm
  exact hm

theorem frequent_lift (hd : 2 ≤ D) (hr : 0 < r) (k : ℕ) :
    ∃ G N s : ℕ, 0 < G ∧ 0 < s ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ L M : ℕ, 0 < L → 0 < M → L*(G*M) ≤ P.card →
      ∀ p : ℂ → Finset ℂ → Prop, Frequent P D L (2*r*s) p →
        Frequent P D (L*(G*M)) r (Adding P (L*(G*M)) s k p) := by
  obtain ⟨G,N,s,hg,hs,hu⟩ := rich_substars hd (show 0 < 2*r by omega) k
  refine ⟨G,N,s,hg,hs,?_⟩
  intro P hp hn hm he L M hl hM hsize p hf A hA hsel
  let K := L*(G*M)
  let a := periods P.card D K
  have hk : 0 < K := by unfold K;positivity
  have hu' := hu P hp hn hm he (L*M) (by positivity)
  rw [←Nat.mul_assoc,Nat.mul_comm G L,Nat.mul_assoc] at hu'
  have h₀ : 2*r*selections P a (noBundle P K s k A) < P.card^2 :=
    lt_of_not_ge fun h => hu' hsize _ (no_bundle_sub hA) h (no_bundle_not hk)
  obtain ⟨B,hB,h₁,h₂⟩ := first_family hp hk hA s k a
  have hm' : 0 < G*M := Nat.mul_pos hg hM
  have h₃ : P.card^2 ≤ 2*r*s*selections P (periods P.card D L) (subdivide P L (G*M) B) := by
    rw [subdivision hp hl hm' hsize hm hB]
    change P.card^2 ≤ r*selections P a A at hsel
    change P.card^2 ≤ 2*r*s*selections P a B
    linarith only [h₀,hsel,Nat.mul_le_mul_left (2*r) h₂]
  obtain ⟨j,x,hx,hne,hh⟩ := hf _ (fun _ _ _ => inter_subset_left) h₃
  let b := j/(G*M)
  have hsub : subdivide P L (G*M) B j x ⊆ B b x := inter_subset_right
  obtain ⟨hu,hv⟩ := h₁ b x hx
  have hw := (hv (hne.mono hsub)).shrink hsub
  have ht := hsub.trans hu
  exact ⟨b,x,hx,hne.mono ht,b,hA _ _ hx,_,ht,hh,hw⟩

theorem nested_stars (hd : 2 ≤ D) (hr : 0 < r) (j k : ℕ) :
    ∃ L G H N s t : ℕ, 0 < L ∧ 0 < G ∧ 0 < H ∧ 0 < s ∧ 0 < t ∧
      ∀ P : Finset ℂ, Regular P → N ≤ P.card → (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M T : ℕ, 0 < M → 0 < T →
      let B := L*(G*M)
      let K := B*(H*T)
      K ≤ P.card →
        Frequent P D K r (Adding P K s k (Adding P B t j (Triangular P L))) := by
  obtain ⟨H,N₂,s,hH,hs,h₂⟩ := frequent_lift hd hr k
  obtain ⟨G,N₁,t,hG,ht,h₁⟩ := frequent_lift hd (show 0 < 2*r*s by positivity) j
  obtain ⟨L,N₀,hL,h₀⟩ := triangular_seed hd (show 0 < 2*(2*r*s)*t by positivity)
  refine ⟨L,G,H,N₀+N₁+N₂,s,t,hL,hG,hH,hs,ht,?_⟩
  intro P hp hn hm he M T hM hT B K hsize
  have hB : 0 < B := by unfold B;positivity
  have hb : B ≤ P.card := (Nat.le_mul_of_pos_right B (Nat.mul_pos hH hT)).trans hsize
  have hl : L ≤ P.card := (Nat.le_mul_of_pos_right L (Nat.mul_pos hG hM)).trans hb
  exact h₂ P hp (by omega) hm he B T hB hT hsize _
    (h₁ P hp (by omega) hm he L M hL hM hb _ (h₀ P hp (by omega) hm he hl))


end Directions.Wiring.Sectors
