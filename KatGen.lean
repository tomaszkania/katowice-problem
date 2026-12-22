import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Tail separation for supports of size `< θ`

`θ` is an infinite regular cardinal.  A set `A ⊆ X` lying over a map `π : X → J` is *small* if
`#(π '' A) < θ`.  We show that if `ρ : Z → I` with `#I = θ`, `#Z ≤ θ`, and `π : P → J` is onto with
`#J = θ⁺`, then `P(P)/small` and `P(Z)/small` are not isomorphic.
-/

open Set Cardinal

namespace KatowiceGen

universe u

variable {θ : Cardinal.{u}}

/-- `s ⊆ t` modulo a set whose support has size `< θ`. -/
def Al (θ : Cardinal.{u}) {X J : Type u} (π : X → J) (s t : Set X) : Prop := #(π '' (s \ t)) < θ

/-- Small support. -/
def Sm (θ : Cardinal.{u}) {X J : Type u} (π : X → J) (s : Set X) : Prop := #(π '' s) < θ

section basic
variable {X J : Type u} {π : X → J}

lemma lt_mono {J : Type u} {A B : Set J} (h : A ⊆ B) (hB : #B < θ) : #A < θ :=
  (mk_le_mk_of_subset h).trans_lt hB

lemma lt_union (hθ : ℵ₀ ≤ θ) {J : Type u} {A B : Set J} (hA : #A < θ) (hB : #B < θ) :
    #(A ∪ B : Set J) < θ :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt hθ hA hB)

lemma lt_single (hθ : ℵ₀ ≤ θ) {J : Type u} (a : J) : #({a} : Set J) < θ := by
  rw [mk_singleton]; exact one_lt_aleph0.trans_le hθ

lemma lt_biUnion (hθ : θ.IsRegular) {J K : Type u} {s : Set K} {t : K → Set J} (hs : #s < θ)
    (h : ∀ a ∈ s, #(t a) < θ) : #(⋃ a ∈ s, t a) < θ :=
  (card_biUnion_lt_iff_forall_of_isRegular hθ hs).2 h

lemma le_biUnion (hθ : ℵ₀ ≤ θ) {J K : Type u} {s : Set K} {t : K → Set J} (hs : #s ≤ θ)
    (h : ∀ a ∈ s, #(t a) ≤ θ) : #(⋃ a ∈ s, t a) ≤ θ := by
  have h1 : (⨆ x : s, #(t x.1)) ≤ θ := ciSup_le' fun x => h x.1 x.2
  calc #(⋃ a ∈ s, t a) ≤ #s * ⨆ x : s, #(t x.1) := mk_biUnion_le t s
    _ ≤ θ * θ := mul_le_mul' hs h1
    _ = θ := mul_eq_self hθ

lemma Sm.mono {s t : Set X} (h : s ⊆ t) (ht : Sm θ π t) : Sm θ π s := lt_mono (image_mono h) ht

lemma Sm.union (hθ : ℵ₀ ≤ θ) {s t : Set X} (hs : Sm θ π s) (ht : Sm θ π t) : Sm θ π (s ∪ t) := by
  unfold Sm; rw [image_union]; exact lt_union hθ hs ht

lemma sm_empty (hθ : ℵ₀ ≤ θ) : Sm θ π (∅ : Set X) := by
  simpa [Sm] using aleph0_pos.trans_le hθ

lemma Al.of_subset (hθ : ℵ₀ ≤ θ) {s t : Set X} (h : s ⊆ t) : Al θ π s t := by
  have := sm_empty (π := π) hθ
  rwa [← diff_eq_empty.mpr h] at this

lemma Al.trans (hθ : ℵ₀ ≤ θ) {a b c : Set X} (h : Al θ π a b) (k : Al θ π b c) : Al θ π a c :=
  Sm.mono (fun x hx => by
    by_cases hb : x ∈ b
    · exact Or.inr ⟨hb, hx.2⟩
    · exact Or.inl ⟨hx.1, hb⟩) (Sm.union hθ h k)

lemma Al.inter (hθ : ℵ₀ ≤ θ) {a b c : Set X} (h : Al θ π a b) (k : Al θ π a c) :
    Al θ π a (b ∩ c) :=
  Sm.mono (fun x hx => by
    by_cases hb : x ∈ b
    · exact Or.inr ⟨hx.1, fun hc => hx.2 ⟨hb, hc⟩⟩
    · exact Or.inl ⟨hx.1, hb⟩) (Sm.union hθ h k)

lemma Al.sm (hθ : ℵ₀ ≤ θ) {a b : Set X} (h : Al θ π a b) (hb : Sm θ π b) : Sm θ π a :=
  Sm.mono (fun x hx => by
    by_cases hxb : x ∈ b
    · exact Or.inr hxb
    · exact Or.inl ⟨hx, hxb⟩) (Sm.union hθ h hb)

lemma Al.of_sm {a : Set X} (h : Sm θ π a) (b : Set X) : Al θ π a b := Sm.mono diff_subset h

lemma Al.inter_sm (hθ : ℵ₀ ≤ θ) {a b a' b' : Set X} (h : Al θ π a a') (k : Al θ π b b')
    (hf : Sm θ π (a' ∩ b')) : Sm θ π (a ∩ b) :=
  Al.sm hθ (Al.inter hθ ((Al.of_subset hθ inter_subset_left).trans hθ h)
    ((Al.of_subset hθ inter_subset_right).trans hθ k)) hf

end basic

/-- Trimming. -/
lemma trim (hθ : θ.IsRegular) {T Z K : Type u} [LinearOrder T] [WellFoundedLT T]
    (hT : ∀ t : T, #(Iic t) < θ) (ρ : Z → T) (enc : K → T) (henc : Function.Injective enc)
    (d : Z → K) (A : K → Set Z) (hA : ∀ i j, i ≠ j → Sm θ ρ (A i ∩ A j)) :
    ∃ a : Z → K, (∀ z, (z ∈ A (a z) ∧ enc (a z) ≤ ρ z) ∨ a z = d z) ∧
      ∀ k, Al θ ρ (A k) (a ⁻¹' {k}) := by
  classical
  have key : ∀ z, ∃ k, ((z ∈ A k ∧ enc k ≤ ρ z) ∨ k = d z) ∧
      ∀ j, z ∈ A j → enc j ≤ ρ z → z ∈ A k ∧ enc k ≤ enc j := by
    intro z
    by_cases h : ({k | z ∈ A k ∧ enc k ≤ ρ z} : Set K).Nonempty
    · obtain ⟨k, hk, hmin⟩ := (InvImage.wf enc (wellFounded_lt (α := T))).has_min _ h
      exact ⟨k, Or.inl hk, fun j hj hj' => ⟨hk.1, not_lt.mp (hmin j ⟨hj, hj'⟩)⟩⟩
    · exact ⟨d z, Or.inr rfl, fun j hj hj' => (h ⟨j, hj, hj'⟩).elim⟩
  choose a ha hmin using key
  refine ⟨a, ha, fun k => ?_⟩
  have hs : #(enc ⁻¹' Iic (enc k)) < θ :=
    (mk_preimage_of_injective _ _ henc).trans_lt (hT _)
  refine lt_mono ?_ (lt_union hθ.aleph0_le (hT (enc k))
    (lt_biUnion hθ (s := (enc ⁻¹' Iic (enc k)) \ {k}) (t := fun j => ρ '' (A k ∩ A j))
      (lt_mono diff_subset hs) fun j hj => hA k j (Ne.symm hj.2)))
  rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩
  by_cases hk : enc k ≤ ρ z
  · obtain ⟨h1, h2⟩ := hmin z k hz hk
    exact Or.inr (mem_biUnion (x := a z) ⟨h2, hne⟩ ⟨z, ⟨hz, h1⟩, rfl⟩)
  · exact Or.inl (not_le.mp hk).le

section order
variable {ι T M P : Type u} [LinearOrder ι]

lemma bdd_le (hθ : ℵ₀ ≤ θ) (hI : ∀ a : ι, #(Iic a) ≤ θ) (hU : θ < #ι) {C : Set ι}
    (hC : #C ≤ θ) : ∃ d, ∀ c ∈ C, c < d := by
  by_contra h
  push Not at h
  have h1 : (univ : Set ι) ⊆ ⋃ c ∈ C, Iic c := fun d _ => by
    obtain ⟨c, hc, hd⟩ := h d
    exact mem_biUnion hc hd
  have := (mk_le_mk_of_subset h1).trans (le_biUnion hθ hC fun c _ => hI c)
  rw [mk_univ] at this
  exact absurd hU (not_lt.mpr this)

lemma bdd_lt (hθ : θ.IsRegular) (hI : ∀ a : ι, #(Iic a) < θ) (hU : θ ≤ #ι) {C : Set ι}
    (hC : #C < θ) : ∃ d, ∀ c ∈ C, c < d := by
  by_contra h
  push Not at h
  have h1 : (univ : Set ι) ⊆ ⋃ c ∈ C, Iic c := fun d _ => by
    obtain ⟨c, hc, hd⟩ := h d
    exact mem_biUnion hc hd
  have := (mk_le_mk_of_subset h1).trans_lt (lt_biUnion hθ hC fun c _ => hI c)
  rw [mk_univ] at this
  exact absurd hU (not_le.mpr this)

/-- Tail separation. -/
lemma tail_separation (hθ : ℵ₀ ≤ θ) (hI : ∀ a : ι, #(Iic a) ≤ θ) (hUn : θ < #ι)
    (π : P → T × ι) (U V : ι → Set P)
    (hU : ∀ a, #(π '' U a) ≤ θ) (hV : ∀ a, #(π '' V a) ≤ θ)
    (h1 : ∀ d, ∃ b, ∀ a ≥ b, Sm θ π (U a ∩ {x | (π x).2 < d}))
    (h2 : ∀ W, ∃ b, ∀ a ≥ b, Al θ π (U a) W → Al θ π (V a) W) :
    ∃ b, ∀ a ≥ b, Al θ π (V a) (U a) := by
  classical
  by_contra hbad
  push Not at hbad
  let H : ι → Set P := fun a => U a ∪ V a
  have hH : ∀ d, ∃ b, ∀ a ≥ b, Sm θ π (H a ∩ {x | (π x).2 < d}) := by
    intro d
    obtain ⟨b, hb⟩ := h1 d
    obtain ⟨c, hc⟩ := h2 {x | (π x).2 < d}ᶜ
    refine ⟨max b c, fun a ha => ?_⟩
    have hu := hb a (le_trans (le_max_left _ _) ha)
    have hv := hc a (le_trans (le_max_right _ _) ha) (by
      unfold Al; rw [diff_compl]; exact hu)
    unfold Al at hv; rw [diff_compl] at hv
    change Sm θ π ((U a ∪ V a) ∩ _)
    rw [union_inter_distrib_right]
    exact Sm.union hθ hu hv
  let G : Set (ι × Set P) := {p | ¬ Al θ π (V p.1) (U p.1) ∧ p.2 ⊆ H p.1 ∧ Al θ π (H p.1) p.2}
  obtain ⟨M, hM⟩ : ∃ M, Maximal
      (fun s : Set (ι × Set P) => s ⊆ G ∧ s.PairwiseDisjoint Prod.snd) M := by
    refine zorn_subset {s | s ⊆ G ∧ s.PairwiseDisjoint Prod.snd} fun c hc hch => ?_
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    exact (pairwiseDisjoint_sUnion hch.directedOn).2 fun s hs => (hc hs).2
  obtain ⟨⟨hMG, hMd⟩, hmax⟩ := hM
  have bad_inf : ∀ p ∈ G, ¬ Sm θ π ((V p.1 \ U p.1) ∩ p.2) := by
    rintro p ⟨hp, -, hc⟩ hfin
    refine hp (Sm.mono (fun x hx => ?_) (Sm.union hθ hfin hc))
    by_cases hx2 : x ∈ p.2
    · exact Or.inl ⟨hx, hx2⟩
    · exact Or.inr ⟨Or.inr hx.1, hx2⟩
  have hunb : ∀ b, ∃ p ∈ M, b ≤ p.1 := by
    intro b
    by_contra hb
    push Not at hb
    have hinj : InjOn Prod.fst M := by
      intro p hp q hq hpq
      by_contra hne
      have hd : Disjoint p.2 q.2 := hMd hp hq hne
      refine bad_inf p (hMG hp) (Sm.mono ?_ (hMG hq).2.2)
      rintro x ⟨hx, hxp⟩
      exact ⟨hpq ▸ Or.inr hx.1, fun hxq => disjoint_left.mp hd hxp hxq⟩
    have hMc : #(Prod.fst '' M) ≤ θ := (mk_le_mk_of_subset (by
      rintro _ ⟨p, hp, rfl⟩; exact (hb p hp).le)).trans (hI b)
    have hT : #(⋃ a ∈ Prod.fst '' M, π '' H a) ≤ θ :=
      le_biUnion hθ hMc fun a _ => by
        change #(π '' (U a ∪ V a)) ≤ θ
        rw [image_union]
        exact (mk_union_le _ _).trans ((add_le_add (hU a) (hV a)).trans (add_eq_self hθ).le)
    obtain ⟨d, hd⟩ := bdd_le hθ hI hUn (C := Prod.snd '' (⋃ a ∈ Prod.fst '' M, π '' H a))
      (mk_image_le.trans hT)
    obtain ⟨c, hc⟩ := hH d
    obtain ⟨a, hac, ha⟩ := hbad c
    let p : ι × Set P := (a, H a \ {x | (π x).2 < d})
    have hpG : p ∈ G := ⟨ha, diff_subset, by
      have := hc a hac
      change Sm θ π (H a \ (H a \ _))
      rw [diff_diff_right_self]; exact this⟩
    have hdisj : ∀ q ∈ M, Disjoint p.2 q.2 := fun q hq =>
      disjoint_left.mpr fun x hx hxq => hx.2 (hd _ (mem_image_of_mem _
        (mem_biUnion (mem_image_of_mem _ hq) (mem_image_of_mem _ ((hMG hq).2.1 hxq)))))
    have hpM : p ∈ M := by
      refine hmax (y := insert p M) ⟨insert_subset hpG hMG, ?_⟩ (subset_insert _ _)
        (mem_insert _ _)
      exact hMd.insert fun q hq _ => hdisj q hq
    refine bad_inf p hpG ?_
    have : p.2 = ∅ := disjoint_self.mp (hdisj p hpM)
    rw [this, inter_empty]; exact sm_empty hθ
  let W : Set P := ⋃ p ∈ M, U p.1 ∩ p.2
  obtain ⟨b, hb⟩ := h2 W
  obtain ⟨p, hpM, hbp⟩ := hunb b
  have hsub : U p.1 \ W ⊆ H p.1 \ p.2 := fun x hx =>
    ⟨Or.inl hx.1, fun hxp => hx.2 (mem_biUnion hpM ⟨hx.1, hxp⟩)⟩
  have hUW : Al θ π (U p.1) W := Sm.mono hsub (hMG hpM).2.2
  have hVW : Sm θ π (V p.1 \ W) := hb p.1 hbp hUW
  refine bad_inf p (hMG hpM) (Sm.mono ?_ hVW)
  rintro x ⟨hx, hxp⟩
  refine ⟨hx.1, fun hxW => ?_⟩
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxW
  by_cases hqp : q = p
  · exact hx.2 (hqp ▸ hxq.1)
  · exact disjoint_left.mp (hMd hq hpM hqp) hxq.2 hxp

/-- The generalised grid theorem. -/
theorem core {Z : Type u} (hθ : θ.IsRegular) [LinearOrder T] [WellFoundedLT T]
    (hTc : #T = θ) (hT : ∀ t : T, #(Iic t) < θ)
    (hI : ∀ a : ι, #(Iic a) ≤ θ) (hUn : θ < #ι)
    (π : P → T × ι) (hπ : Function.Surjective π) (ρ : Z → T) (hZ : #Z ≤ θ)
    (f : Set P → Set Z) (hf : ∀ s t, Al θ ρ (f s) (f t) ↔ Al θ π s t)
    (hs : ∀ t, ∃ s, Al θ ρ (f s) t ∧ Al θ ρ t (f s)) : False := by
  classical
  have h0 := hθ.aleph0_le
  obtain ⟨enc, henc⟩ : ∃ enc : Z → T, Function.Injective enc := by
    have : #Z ≤ #T := hTc ▸ hZ
    obtain ⟨e⟩ := (Cardinal.le_def Z T).1 this
    exact ⟨e, e.injective⟩
  choose g hg1 hg2 using hs
  have sub : ∀ {s t : Set Z}, s ⊆ t → Al θ ρ s t := fun h => Al.of_subset h0 h
  have subP : ∀ {s t : Set P}, s ⊆ t → Al θ π s t := fun h => Al.of_subset h0 h
  have f_fin : ∀ s, Sm θ ρ (f s) ↔ Sm θ π s := by
    have h1 : Sm θ ρ (f ∅) :=
      (((hf ∅ (g ∅)).2 (subP (empty_subset _))).trans h0 (hg1 ∅)).sm h0 (sm_empty h0)
    exact fun s => ⟨fun h => ((hf s ∅).1 (Al.of_sm h _)).sm h0 (sm_empty h0),
      fun h => ((hf s ∅).2 (Al.of_sm h _)).sm h0 h1⟩
  have f_inter : ∀ s t, Sm θ ρ (f s ∩ f t) ↔ Sm θ π (s ∩ t) := by
    intro s t
    constructor
    · intro h
      refine (f_fin _).1 (Al.sm h0 (Al.inter h0 ?_ ?_) h)
      · exact (hf _ _).2 (subP inter_subset_left)
      · exact (hf _ _).2 (subP inter_subset_right)
    · intro h
      have hc : Al θ π (g (f s ∩ f t)) (s ∩ t) := Al.inter h0
        ((hf _ _).1 ((hg1 _).trans h0 (sub inter_subset_left)))
        ((hf _ _).1 ((hg1 _).trans h0 (sub inter_subset_right)))
      exact (hg2 _).sm h0 ((f_fin _).2 (hc.sm h0 h))
  let L : T → Set P := fun n => {x | (π x).1 = n}
  let C : ι → Set P := fun a => {x | (π x).2 = a}
  let I : ι → Set P := fun a => {x | (π x).2 < a}
  obtain ⟨row, hrow1, hrow⟩ := trim hθ hT ρ (id : T → T) Function.injective_id ρ
    (fun n => f (L n)) (fun i j hij => (f_inter _ _).2 (by
      have : L i ∩ L j = ∅ := by
        ext x
        simp only [L, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h h' => hij (h.symm.trans h')
      rw [this]; exact sm_empty h0))
  let E : T → Set Z := fun n => row ⁻¹' {n}
  have hrle : ∀ z, row z ≤ ρ z := fun z => by
    rcases hrow1 z with h | h
    · exact h.2
    · exact h.le
  have hrow' : ∀ n, Al θ ρ (E n) (f (L n)) := by
    intro n
    refine lt_mono ?_ (lt_single h0 n)
    rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
    have hz' : row z = n := hz
    rcases hrow1 z with h | h
    · exact (hn (hz' ▸ h.1)).elim
    · exact h.symm.trans hz'
  -- rows met by a small set are few
  have hrowsm : ∀ A : Set Z, Sm θ ρ A → #(row '' A) < θ := by
    intro A hA
    refine lt_mono ?_ (lt_biUnion hθ hA (t := fun x => Iic x) fun x _ => hT x)
    rintro _ ⟨z, hz, rfl⟩
    exact mem_biUnion (mem_image_of_mem ρ hz) (hrle z)
  let B : ι → Set Z := fun a => f (I a)
  let Yc : ι → Set Z := fun a => f (C a)
  have hEB : ∀ n a, ¬ Sm θ ρ (E n \ B a) := by
    intro n a h
    have h1 : Al θ π (L n) (I a) := (hf _ _).1 ((hrow n).trans h0 h)
    have h2 : (fun b : ι => (n, b)) '' Ici a ⊆ π '' (L n \ I a) := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨x, hx⟩ := hπ (n, b)
      refine ⟨x, ⟨?_, ?_⟩, hx⟩
      · change (π x).1 = n; rw [hx]
      · change ¬ (π x).2 < a; rw [hx]; exact not_lt.mpr hb
    have h3 : #(Ici a) < θ := by
      rw [← mk_image_eq (f := fun b : ι => (n, b)) (fun x y hxy => (Prod.mk.inj hxy).2)]
      exact lt_mono h2 h1
    have h4 : #(univ : Set ι) ≤ θ := by
      rw [← Iic_union_Ici (a := a)]
      exact (mk_union_le _ _).trans ((add_le_add (hI a) h3.le).trans (add_eq_self h0).le)
    rw [mk_univ] at h4
    exact absurd hUn (not_lt.mpr h4)
  have hYE : ∀ n a, Sm θ ρ (Yc a ∩ E n) := by
    intro n a
    refine Al.inter_sm h0 (sub subset_rfl) (hrow' n) ((f_inter _ _).2 ?_)
    refine lt_mono ?_ (lt_single h0 (n, a))
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact Prod.ext hx' hx
  have hYi : ∀ a, ¬ Sm θ ρ (Yc a) := by
    intro a h
    have h' : Sm θ π (C a) := (f_fin _).1 h
    have h2 : range (fun n : T => (n, a)) ⊆ π '' C a := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨x, hx⟩ := hπ (n, a)
      exact ⟨x, by change (π x).2 = a; rw [hx], hx⟩
    have h3 := lt_mono h2 h'
    rw [mk_range_eq _ (fun x y hxy => (Prod.mk.inj hxy).1), hTc] at h3
    exact lt_irrefl _ h3
  have hcount : ∀ D : Set Z, (∀ n, Sm θ ρ (D ∩ E n)) → #(π '' g D) ≤ θ := by
    intro D hD
    have : π '' g D ⊆ ⋃ n ∈ (univ : Set T), π '' (g D ∩ L n) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_biUnion (x := (π x).1) (mem_univ _) ⟨x, ⟨hx, rfl⟩, rfl⟩
    refine (mk_le_mk_of_subset this).trans (le_biUnion h0 (by rw [mk_univ, hTc]) fun n _ => ?_)
    exact ((f_inter _ _).1 (Al.inter_sm h0 (hg1 D) (hrow n) (hD n))).le
  have hbound : ∀ D : Set Z, (∀ n, Sm θ ρ (D ∩ E n)) → ∃ d, ∀ a ≥ d, Al θ ρ D (B a) := by
    intro D hD
    obtain ⟨d, hd⟩ := bdd_le h0 hI hUn (mk_image_le (f := Prod.snd) |>.trans (hcount D hD))
    refine ⟨d, fun a ha => (hg2 D).trans h0 ((hf _ _).2 (subP fun x hx => ?_))⟩
    exact lt_of_lt_of_le (hd _ (mem_image_of_mem _ (mem_image_of_mem _ hx))) ha
  have hne : ∀ n a, (E n \ B a).Nonempty := by
    intro n a
    rw [nonempty_iff_ne_empty]
    intro h
    exact hEB n a (h ▸ sm_empty h0)
  choose w hw using hne
  let u : ι → T → T := fun a j => ρ (w j a)
  have hdom : ∀ h : T → T, ∃ d, ∀ a ≥ d, #{j | u a j ≤ h j} < θ := by
    intro h
    obtain ⟨d, hd⟩ := hbound {z | ρ z ≤ h (row z)} (fun n => lt_mono (by
      rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩
      have hzn' : row z = n := hzn
      have hz' : ρ z ≤ h (row z) := hz
      rw [hzn'] at hz'; exact hz') (hT (h n)))
    refine ⟨d, fun a ha => lt_mono ?_ (hrowsm _ (hd a ha))⟩
    intro j hj
    have hr : row (w j a) = j := (hw j a).1
    refine ⟨w j a, ⟨?_, (hw j a).2⟩, hr⟩
    change ρ (w j a) ≤ h (row (w j a))
    rw [hr]; exact hj
  have hT' : θ ≤ #T := hTc.ge
  have hq : ∀ n a, ∃ z ∈ E n \ B a, ∀ y ∈ Yc a ∩ E n, u a (ρ y) < ρ z := by
    intro n a
    obtain ⟨b, hb⟩ := bdd_lt hθ hT hT' (C := u a '' (ρ '' (Yc a ∩ E n)))
      (mk_image_le.trans_lt (hYE n a))
    have : ∃ z ∈ E n \ B a, b < ρ z := by
      by_contra h
      push Not at h
      exact hEB n a (lt_mono (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) (hT b))
    obtain ⟨z, hz, hbz⟩ := this
    exact ⟨z, hz, fun y hy =>
      (hb _ (mem_image_of_mem _ (mem_image_of_mem _ hy))).trans hbz⟩
  choose q hqE hqu using hq
  have hqrow : ∀ n a, row (q n a) = n := fun n a => (hqE n a).1
  let F : Z → Set P := fun t => {x | q (π x).1 (π x).2 = t}
  have hFL : ∀ t, F t ⊆ L (row t) := by
    intro t x hx
    have hx' : q (π x).1 (π x).2 = t := hx
    change (π x).1 = row t
    rw [← hx', hqrow]
  obtain ⟨p, hp, hpF⟩ := trim hθ hT ρ enc henc id (fun t => f (F t) ∩ E (row t))
    (fun i j hij => Sm.mono (inter_subset_inter inter_subset_left inter_subset_left)
      ((f_inter (F i) (F j)).2 (by
        have : F i ∩ F j = ∅ := by
          ext x
          simp only [F, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun h h' => hij (h.symm.trans h')
        rw [this]; exact sm_empty h0)))
  have hprow : ∀ z, row (p z) = row z := by
    intro z
    rcases hp z with h | h
    · exact h.1.2.symm
    · rw [h]; rfl
  -- `p` sends one fibre of `ρ` to a small set
  have hpcol : ∀ x : T, Sm θ ρ (p '' (ρ ⁻¹' {x})) := by
    intro x
    refine lt_mono ?_ (lt_union h0 (mk_image_le (f := ρ) |>.trans_lt
      ((mk_preimage_of_injective enc (Iic x) henc).trans_lt (hT x))) (lt_single h0 x))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : ρ z = x := hz
    rcases hp z with h | h
    · exact Or.inl ⟨p z, by change enc (p z) ≤ x; rw [← hz']; exact h.2, rfl⟩
    · right; rw [h]; exact hz
  have hpsm : ∀ A : Set Z, Sm θ ρ A → Sm θ ρ (p '' A) := by
    intro A hA
    refine lt_mono ?_ (lt_biUnion hθ hA (t := fun x => ρ '' (p '' (ρ ⁻¹' {x})))
      fun x _ => hpcol x)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact mem_biUnion (mem_image_of_mem ρ hz) ⟨p z, ⟨z, rfl, rfl⟩, rfl⟩
  have hFp : ∀ t, Al θ ρ (f (F t)) (p ⁻¹' {t}) := fun t =>
    (Al.inter h0 (sub subset_rfl)
      (((hf _ _).2 (subP (hFL t))).trans h0 (hrow _))).trans h0 (hpF t)
  let Q : ι → Set Z := fun a => range fun n => q n a
  let R : ι → Set Z := fun a => p '' Yc a
  have hfixed : ∀ S : Set Z, ∃ b, ∀ a ≥ b, Al θ ρ (Q a) S → Al θ ρ (R a) S := by
    intro S
    let W := g (p ⁻¹' S)
    have hW : ∀ t ∈ S, Al θ π (F t) W := fun t ht =>
      (hf _ _).1 (((hFp t).trans h0 (sub (preimage_mono (singleton_subset_iff.2 ht)))).trans h0
        (hg2 _))
    obtain ⟨b, hb⟩ := bdd_le h0 hI hUn (C := Prod.snd '' ⋃ t ∈ S, π '' (F t \ W))
      (mk_image_le.trans (le_biUnion h0 ((mk_set_le S).trans hZ) fun t ht => (hW t ht).le))
    refine ⟨b, fun a ha hQ => ?_⟩
    have hCW : Al θ π (C a) W := by
      refine lt_mono ?_ (mk_image_le (f := fun n : T => (n, a)) |>.trans_lt (hrowsm _ hQ))
      rintro _ ⟨x, ⟨hx, hxW⟩, rfl⟩
      have hx' : (π x).2 = a := hx
      refine ⟨(π x).1, ⟨q (π x).1 a, ⟨⟨_, rfl⟩, fun hS => ?_⟩, hqrow _ _⟩, by rw [← hx']⟩
      have := hb (π x).2 (mem_image_of_mem _ (mem_biUnion hS
        ⟨x, ⟨by change q (π x).1 (π x).2 = _; rw [hx'], hxW⟩, rfl⟩))
      rw [hx'] at this
      exact absurd this (not_lt.mpr ha)
    have h3 : Al θ ρ (Yc a) (p ⁻¹' S) := ((hf _ _).2 hCW).trans h0 (hg1 _)
    refine Sm.mono ?_ (hpsm _ h3)
    rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
    exact ⟨x, ⟨hx, hxS⟩, rfl⟩
  have hQE : ∀ a n, Sm θ ρ (Q a ∩ E n) := by
    intro a n
    refine lt_mono ?_ (lt_single h0 (ρ (q n a)))
    rintro _ ⟨_, ⟨⟨m, rfl⟩, hm⟩, rfl⟩
    have : row (q m a) = n := hm
    rw [hqrow] at this
    rw [this]; rfl
  have hRE : ∀ a n, Sm θ ρ (R a ∩ E n) := by
    intro a n
    refine Sm.mono ?_ (hpsm _ (hYE n a))
    rintro _ ⟨⟨x, hx, rfl⟩, hm⟩
    have : row (p x) = n := hm
    exact ⟨x, ⟨hx, (hprow x).symm.trans this⟩, rfl⟩
  obtain ⟨b₁, hb₁⟩ := tail_separation h0 hI hUn π (fun a => g (Q a)) (fun a => g (R a))
    (fun a => hcount _ (hQE a)) (fun a => hcount _ (hRE a))
    (fun d => ⟨d, fun a ha => (f_inter _ (I d)).1 (Al.inter_sm h0 (hg1 _)
      ((hf (I d) (I a)).2 (subP fun x hx => lt_of_lt_of_le hx ha)) (by
        have : Q a ∩ f (I a) = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨n, rfl⟩
          exact (hqE n a).2
        rw [this]; exact sm_empty h0))⟩)
    (fun W => by
      obtain ⟨b, hb⟩ := hfixed (f W)
      refine ⟨b, fun a ha h => (hf _ _).1 ((hg1 _).trans h0 (hb a ha ?_))⟩
      exact (hg2 _).trans h0 ((hf _ _).2 h))
  have hh : ∀ x : T, ∃ b, ∀ c ∈ ρ '' (p '' (ρ ⁻¹' {x})), c < b := fun x =>
    bdd_lt hθ hT hT' (hpcol x)
  choose h hh using hh
  obtain ⟨b₂, hb₂⟩ := hdom h
  let a := max b₁ b₂
  have hRQ : Al θ ρ (R a) (Q a) :=
    ((hg2 _).trans h0 ((hf _ _).2 (hb₁ a (le_max_left _ _)))).trans h0 (hg1 _)
  have hfin : Sm θ ρ (R a) := by
    have hs : Sm θ ρ (ρ ⁻¹' {j | u a j ≤ h j}) :=
      lt_mono (image_preimage_subset _ _) (hb₂ a (le_max_right _ _))
    refine Sm.mono ?_ (Sm.union h0 hRQ (hpsm _ hs))
    rintro _ ⟨x, hx, rfl⟩
    by_cases hpx : p x ∈ Q a
    · right
      obtain ⟨n, hn⟩ := hpx
      have hn' : q n a = p x := hn
      have hxn : row x = n := by rw [← hprow, ← hn', hqrow]
      refine ⟨x, ?_, rfl⟩
      have h1 : u a (ρ x) < ρ (p x) := hn' ▸ hqu n a x ⟨hx, hxn⟩
      exact (h1.trans (hh (ρ x) _ ⟨p x, ⟨x, rfl, rfl⟩, rfl⟩)).le
    · exact Or.inl ⟨⟨x, hx, rfl⟩, hpx⟩
  refine hYi a (lt_mono ?_ (lt_biUnion hθ (hrowsm _ hfin) (t := fun n => ρ '' (Yc a ∩ E n))
    fun n _ => hYE n a))
  rintro _ ⟨x, hx, rfl⟩
  exact mem_biUnion (x := row x) ⟨p x, ⟨x, hx, rfl⟩, hprow x⟩ ⟨x, ⟨hx, rfl⟩, rfl⟩

end order

/-- An isomorphism of the quotients `P(X)/small`, on representatives. -/
def QuotIso (θ : Cardinal.{u}) {X J Y I : Type u} (π : X → J) (ρ : Y → I) : Prop :=
  ∃ f : Set X → Set Y, (∀ s t, Al θ ρ (f s) (f t) ↔ Al θ π s t) ∧
    ∀ t, ∃ s, Al θ ρ (f s) t ∧ Al θ ρ t (f s)

/-- Main theorem, successor step: supports in `θ⁺` against supports in `θ`, arbitrary nonempty
fibres on the large side, fibres of size `≤ θ` on the small side. -/
theorem not_quotIso (hθ : θ.IsRegular) {X J Y I : Type u} (π : X → J) (ρ : Y → I)
    (hπ : Function.Surjective π) (hJ : #J = Order.succ θ) (hI : #I = θ) (hY : #Y ≤ θ) :
    ¬ QuotIso θ π ρ := by
  rintro ⟨f, hf, hs⟩
  have h0 := hθ.aleph0_le
  let T := θ.ord.ToType
  let ι := (Order.succ θ).ord.ToType
  have hT : #T = θ := mk_ord_toType _
  have hι : #ι = Order.succ θ := mk_ord_toType _
  have iic : ∀ {α : Type u} [LinearOrder α] (a : α), #(Iic a) ≤ #(Iio a) + 1 := by
    intro α _ a
    rw [← Iio_union_right]
    exact (mk_union_le _ _).trans (by rw [mk_singleton])
  have hT1 : ∀ t : T, #(Iic t) < θ := fun t =>
    (iic t).trans_lt (add_lt_of_lt h0 (show #(Iio t) < θ by simpa [T] using mk_Iio_lt t) (one_lt_aleph0.trans_le h0))
  have hι1 : ∀ a : ι, #(Iic a) ≤ θ := fun a =>
    (iic a).trans ((add_le_add (Order.lt_succ_iff.mp (show #(Iio a) < Order.succ θ by simpa [ι] using mk_Iio_lt a))
      (one_le_aleph0.trans h0)).trans (add_eq_self h0).le)
  obtain ⟨φ⟩ : Nonempty (J ≃ T × ι) := by
    rw [← Cardinal.eq, mk_prod, lift_id, lift_id, hT, hι, hJ,
      mul_eq_right (h0.trans (Order.le_succ θ)) (Order.le_succ θ) hθ.pos.ne']
  obtain ⟨ψ⟩ : Nonempty (I ≃ T) := by rw [← Cardinal.eq, hI, hT]
  have eφ : ∀ s t, Al θ (φ ∘ π) s t ↔ Al θ π s t := fun s t => by
    unfold Al; rw [image_comp, mk_image_eq φ.injective]
  have eψ : ∀ s t, Al θ (ψ ∘ ρ) s t ↔ Al θ ρ s t := fun s t => by
    unfold Al; rw [image_comp, mk_image_eq ψ.injective]
  refine core hθ hT hT1 hι1 (hι ▸ Order.lt_succ θ) (φ ∘ π) (φ.surjective.comp hπ) (ψ ∘ ρ) hY f
    (fun s t => by rw [eφ, eψ, hf]) (fun t => ?_)
  obtain ⟨s, h1, h2⟩ := hs t
  exact ⟨s, (eψ _ _).2 h1, (eψ _ _).2 h2⟩

end KatowiceGen

#print axioms KatowiceGen.not_quotIso
