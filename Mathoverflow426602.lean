module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Topological Monoid and Semiring Structures on a Closed Interval

Self-contained classification, compact-open moduli homotopy type, and isomorphism-orbit closure
geometry of all topological monoid, topological commutative monoid, topological semiring, and
non-absorbing-zero topological bi-monoid semiring structures on a nondegenerate closed real
interval `[a, b]` (`a < b`), resolving all four questions of Tim Campion (MathOverflow 426602)
together with their non-commutative counterparts.
-/

section
open Real Set Filter Homeomorph ContinuousMap
private abbrev qa := ℝ
private abbrev qb := @Subtype.ext
private abbrev qd (a b : ℝ) := Set.Icc a b
private abbrev vF (a b : ℝ) := Set.Ioo a b
private abbrev vi := ENNReal
private abbrev zJ := @closure
private abbrev qc := @continuous_subtype_val
private abbrev qe := @continuous_const
private abbrev qD := @continuous_fst
private abbrev qz := @continuous_snd
private abbrev zP := @continuous_id
private abbrev xw := @continuous_eval_const
private abbrev zF := @continuous_iff_continuousAt
private abbrev qi := @Continuous.subtype_mk
private abbrev kO := @Continuous.if_le
private abbrev qf := @max_eq_right
private abbrev qm := @max_eq_left
private abbrev qh := @min_eq_right
private abbrev qo := @min_eq_left
private abbrev ql := @min_le_left
private abbrev qR := @min_le_right
private abbrev qp := @le_max_left
private abbrev zT := @le_max_right
private abbrev z4 := @le_max_of_le_left
private abbrev k3 := @le_max_of_le_right
private abbrev qu := @min_le_of_left_le
private abbrev qX := @min_le_of_right_le
private abbrev xq := @min_assoc
private abbrev xs := @max_assoc
private abbrev jv := @min_comm
private abbrev kc := @max_comm
private abbrev qv := @le_total
private abbrev qE := @le_refl
private abbrev qZ := @le_antisymm
private abbrev qx := @zero_le_one
private abbrev vt := @zero_lt_one
private abbrev qy := @lt_of_le_of_ne
private abbrev qH := @lt_of_not_ge
private abbrev q9 := @le_of_not_gt
private abbrev v8 := @le_of_not_ge
private abbrev jE := @lt_of_le_of_lt
private abbrev q3 := @eq_or_lt_of_le
private abbrev qV := @div_nonneg
private abbrev zo := @sub_nonneg
private abbrev vy := @add_nonneg
private abbrev zk := @mul_nonneg
private abbrev zW := @div_le_one
private abbrev k4 := @div_lt_one
private abbrev zf := @div_le_div_of_nonneg_right
private abbrev vz := @div_lt_div_of_pos_right
private abbrev zZ := @mul_le_mul_of_nonneg_left
private abbrev zE := @mul_le_of_le_one_left
private abbrev zr := @mul_le_of_le_one_right
private abbrev kk := @mul_lt_mul_of_pos_left
private abbrev zG := @add_sub_cancel_left
private abbrev xK := @add_sub_cancel
private abbrev kP := @sub_le_sub_right
private abbrev zw := @intermediate_value_Icc
private abbrev jL := @intermediate_value_Icc'
private abbrev xT := @isClosed_singleton
private abbrev jn := @isClosed_eq
private abbrev xB := @dist_nonneg
private abbrev j2 := @dist_comm
private abbrev xU := @abs_nonneg
private abbrev zi := @abs_of_nonneg
private abbrev jl := @abs_of_pos
private abbrev jq := @abs_le
private abbrev jr := @abs_lt
private abbrev x4 := @half_pos
private abbrev kQ := @half_lt_self
private abbrev zH := @sub_pos
private abbrev k0 := @div_pos
private abbrev xP := @sub_self
private abbrev x5 := @abs_zero
private noncomputable abbrev qY := @Classical.propDecidable
private noncomputable abbrev kd := @Classical.choose
private noncomputable abbrev vd := @Classical.choose_spec
private abbrev qn := @Subtype.val
private abbrev qF := @Subtype.coe_lt_coe
private abbrev qP := @Subtype.coe_le_coe
private abbrev zc := @ContinuousMap.dist_le
private abbrev qT := @ContinuousMap.dist_apply_le_dist
private abbrev q6 {a} [Preorder a] := @Filter.atTop a _
private abbrev xt := @Filter.Eventually.of_forall
private abbrev xD := @Filter.tendsto_add_atTop_iff_nat
private abbrev z3 := @tendsto_const_nhds
private abbrev xk := @tendsto_nhds_unique
private abbrev x1 := @tendsto_subtype_rng
private abbrev xp := @tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
private abbrev xz := @tendsto_pow_atTop_nhds_zero_of_lt_one
private abbrev q7 := @Metric.tendsto_nhds
private abbrev zb := @Metric.mem_closure_iff
private abbrev vR := @Metric.continuousAt_iff
private abbrev z8 := @Metric.continuousWithinAt_iff
private abbrev vc := @Metric.eventually_nhds_iff
private noncomputable abbrev zh := @ENNReal.toReal_nonneg
private noncomputable abbrev xL := @ENNReal.toReal_ofReal
private noncomputable abbrev vL := @ENNReal.ofReal_ne_top
private noncomputable abbrev v9 := @Real.exp_pos
private noncomputable abbrev jo := @Real.exp_le_exp
private noncomputable abbrev jP := @Real.exp_le_one_iff
private noncomputable abbrev zK := @Real.rpow_nonneg
private noncomputable abbrev jd := @Real.rpow_pos_of_pos
private noncomputable abbrev vj := @Real.dist_eq
private abbrev vO := @Set.disjoint_left
private abbrev j1 := @Set.mem_singleton_iff
private abbrev kT {a b} := @Function.Surjective a b
private abbrev zV {a b} [Preorder a] [Preorder b] := @StrictMono a b _ _
private abbrev zd {a b} [TopologicalSpace a] [TopologicalSpace b] := @ContinuousOn a b _ _
private abbrev zI {a} [TopologicalSpace a] := @IsClosed a _
private abbrev qq := @congrArg
private abbrev kr := @not_le
private abbrev q4 := @max_le
private abbrev ze := @le_min
private abbrev vA := @lt_min
private abbrev qO := @if_pos
private abbrev zL := @if_neg
private abbrev jA := @dif_pos
private abbrev zA := @Or.inl
private abbrev z1 := @Or.inr
private abbrev vP := @Prod.ext
private abbrev kU := @mem_closure_iff_seq_limit
private abbrev kG := @le_csSup
private abbrev vQ := @max_self
private abbrev jw := @min_self
private noncomputable abbrev kp := @Real.rpow_mul
private abbrev qJ := @ContinuousMap.coe_mk
private abbrev zl := @Homeomorph.trans_apply
private abbrev q1 := @Homeomorph.symm_apply_apply
private abbrev jV := @Homeomorph.apply_symm_apply
private abbrev kl := @le_add_of_nonneg_right
private abbrev kH := @div_self
private abbrev v1 := @lt_mem_nhds
private abbrev je := @gt_mem_nhds
private abbrev jk {a} [PartialOrder a] [OrderBot a] := @Disjoint a _ _
private abbrev xE := @mul_div_cancel
private abbrev zM := @mul_div_cancel_left
private noncomputable abbrev j6 := @ENNReal.toReal_le_toReal
private abbrev vB := @Metric.tendsto_nhdsWithin_nhds
private abbrev j7 := @abs_of_nonpos
private abbrev jW := @Nat.lt_succ_self
private abbrev vC := @lt_trichotomy
private abbrev jp := @max_le_max_left
private abbrev xQ := @min_le_min_left
private abbrev ke := @sub_sub_cancel
private abbrev x3 := @div_le_div_iff_of_pos_right
private abbrev jM := @Homeomorph.homeomorph_mk_coe
private abbrev vK := @isClosed_iInter
private abbrev v5 := @Finset.mem_insert_of_mem
private abbrev qI : Type := qd (0 : qa) 1
private abbrev zY (a b : qa) : Type := C(qd a b × qd a b, qd a b)
private def qK {a b : qa} (m : zY a b) (u : qd a b) : Prop :=
 (∀x y z,m (m (x,y),z)=m (x,m (y,z))) ∧ ∀x,m (u,x)=x∧m (x,u)=x
private def zD {a b : qa} (m : zY a b) : Prop := ∀ x y, m (x, y) = m (y, x)
private def qA {a b : qa} (m : zY a b) (z : qd a b) : Prop :=
 ∀x,m (z,x)=z∧m (x,z)=z
private def i0 : qI := ⟨0, left_mem_Icc.mpr qx⟩
private def i1 : qI := ⟨1, right_mem_Icc.mpr qx⟩
private def xA (x : qa) (a : 0 ≤ x) (b : x ≤ 1) : qI := ⟨x, a, b⟩
private theorem zQ {a b : qa} {m : zY a b} {u v : qd a b} (c : qK m u) (d : qK m v) : u = v :=
 ((d.2 u).2.symm).trans (c.2 v).1
private theorem vx {a b : qa} {m : zY a b} {z w : qd a b} (c : qA m z) (d : qA m w) : z = w :=
 ((c w).1.symm).trans (d z).2
private noncomputable def zg {a b : qa} (c : a < b) : qd a b ≃ₜ qI where
  toFun x := ⟨(x.1 - a) / (b - a),
    qV (zo.mpr x.2.1) (zH.mpr c).le,
    (zW (zH.mpr c)).mpr (kP x.2.2 a)⟩
  invFun y := ⟨a + (b - a) * y.1,
    kl (zk (zH.mpr c).le y.2.1),
    by linarith [zr (zH.mpr c).le y.2.2]⟩
  left_inv x := qb (by dsimp; rw [mul_div_cancel₀ _ (sub_ne_zero.mpr c.ne')]; ring)
  right_inv y := qb (by
    dsimp; rw [zG, mul_div_cancel_left₀ _ (sub_ne_zero.mpr c.ne')])
  continuous_toFun := qi
    ((qc.sub qe).div_const _) _
  continuous_invFun := qi
    (qe.add (qe.mul qc)) _
private theorem xg {a b : qa} (c : a < b) : zg c ⟨a, left_mem_Icc.mpr c.le⟩ = i0 :=
 qb (by simp[zg,i0])
private theorem z9 {a b : qa} (c : a < b) : zg c ⟨b, right_mem_Icc.mpr c.le⟩ = i1 :=
 qb (by simp[zg,i1,sub_ne_zero.mpr c.ne'])
private theorem jJ {a b : qa} (c : a < b) : zV (fun x : qd a b => ((zg c x : qI) : qa)) :=
 fun _ _ h=>vz (sub_lt_sub_right (qF.mpr h) a) (zH.mpr c)
private noncomputable def xN (a b : qa) : qd a b ≃ₜ qd a b where
  toFun x := ⟨a + b - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨a + b - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := qb (by dsimp; ring)
  right_inv x := qb (by dsimp; ring)
  continuous_toFun := qi (qe.sub qc) _
  continuous_invFun := qi (qe.sub qc) _
private def qk {c a b d : qa} (φ : qd c a ≃ₜ qd b d) (m : zY c a) :
    zY b d where
  toFun p := φ (m (φ.symm p.1, φ.symm p.2))
  continuous_toFun := φ.continuous.comp (m.continuous.comp
    ((φ.symm.continuous.comp qD).prodMk (φ.symm.continuous.comp qz)))
private theorem qG {b a c d : qa} (φ : qd b a ≃ₜ qd c d) {m : zY b a} {u : qd b a} (f : qK m u) :
 qK (qk φ m) (φ u) := by
 refine⟨fun x y z=> ?_,fun x=> ?_⟩
 · simp[qk,f.1]
 · simp[qk,(f.2 _).1,(f.2 _).2]
private theorem xj {b a c d : qa} (φ : qd b a ≃ₜ qd c d) {m : zY b a} (f : zD m) : zD (qk φ m) :=
 fun x y=>by simp[qk,f (φ.symm x) (φ.symm y)]
private theorem zj {b a c d : qa} (φ : qd b a ≃ₜ qd c d) {m : zY b a} {z : qd b a} (f : qA m z) :
 qA (qk φ m) (φ z) :=
 fun x=>by simp[qk,(f _).1,(f _).2]
private theorem zn {b a c d : qa} (φ : qd b a ≃ₜ qd c d) (m : zY b a) : qk φ.symm (qk φ m) = m := by
 ext p;simp[qk]
private noncomputable def qB : vi ≃ₜ qI :=
  (OrderIso.toHomeomorph
    { toFun := fun x : vi =>
        if h : x = ⊤ then i1
        else ⟨x.toReal / (1 + x.toReal),
          qV zh (by linarith [zh (a := x)]),
          (zW (by linarith [zh (a := x)])).mpr (by linarith)⟩
      invFun := fun u : qI =>
        if u.1 = 1 then ⊤ else ENNReal.ofReal (u.1 / (1 - u.1))
      left_inv := fun x => by
        by_cases b : x = ⊤
        · simp [b, i1]
        · have p : 0 ≤ x.toReal := zh
          have i : 0 < 1 + x.toReal := by linarith
          have k : x.toReal / (1 + x.toReal) ≠ 1 := by
            rw [ne_eq, div_eq_one_iff_eq i.ne']; linarith
          have c : 1 - x.toReal / (1 + x.toReal) = 1 / (1 + x.toReal) := by
            field_simp; ring
          simp only [b, ↓reduceDIte, k, ↓reduceIte, c, div_div_div_cancel_right₀ i.ne',
            div_one, ENNReal.ofReal_toReal b]
      right_inv := fun u => by
        by_cases n : u.1 = 1
        · apply qb; simp [n, i1]
        · have l : u.1 < 1 := qy u.2.2 n
          have c : 0 < 1 - u.1 := zH.mpr l
          have j : 0 ≤ u.1 / (1 - u.1) := qV u.2.1 c.le
          have m : (ENNReal.ofReal (u.1 / (1 - u.1))).toReal = u.1 / (1 - u.1) :=
            xL j
          apply qb
          simp only [n, ↓reduceIte, ENNReal.ofReal_ne_top, ↓reduceDIte, m]
          field_simp; ring
      map_rel_iff' := by
        intro x y
        constructor
        · intro h
          by_cases d : y = ⊤
          · simp [d]
          · by_cases b : x = ⊤
            · exfalso
              change (if h : x = ⊤ then i1 else _).1 ≤ (if h : y = ⊤ then i1 else _).1 at h
              simp only [b, d, ↓reduceDIte, i1] at h
              have i : 0 < 1 + y.toReal := by linarith [zh (a := y)]
              linarith [(k4 i).mpr ((by linarith) : y.toReal < 1 + y.toReal)]
            · change (if h : x = ⊤ then i1 else _).1 ≤ (if h : y = ⊤ then i1 else _).1 at h
              simp only [b, d, ↓reduceDIte] at h
              have f : 0 < 1 + x.toReal := by linarith [zh (a := x)]
              have g : 0 < 1 + y.toReal := by linarith [zh (a := y)]
              rw [div_le_div_iff₀ f g] at h
              exact (j6 b d).mp (by nlinarith)
        · intro h
          change (if h : x = ⊤ then i1 else _).1 ≤ (if h : y = ⊤ then i1 else _).1
          by_cases d : y = ⊤
          · simp only [d, ↓reduceDIte, i1]
            by_cases b : x = ⊤
            · simp [b]
            · simp only [b, ↓reduceDIte]
              exact (zW (by linarith [zh (a := x)])).mpr (by linarith)
          · have b : x ≠ ⊤ := ne_top_of_le_ne_top d h
            simp only [b, d, ↓reduceDIte]
            have o : x.toReal ≤ y.toReal := (j6 b d).mpr h
            have f : 0 < 1 + x.toReal := by linarith [zh (a := x)]
            have g : 0 < 1 + y.toReal := by linarith [zh (a := y)]
            rw [div_le_div_iff₀ f g]; nlinarith })
private theorem z7 {a b : qa} {f : qa → qa} (o : zd f (qd a b)) (c : InjOn f (qd a b))
 (l : ∀ x ∈ qd a b, f x ∈ qd a b) {u : qa} (d : a < u) (g : u < b) : f u ≠ a ∧ f u ≠ b := by
 have s:a≤b:=(d.trans g).le;have m:a∈qd a b:=⟨qE a,s⟩;have n:b∈qd a b:=⟨s,qE b⟩
 have p:u∈qd a b:=⟨d.le,g.le⟩;refine⟨fun r=> ?_,fun q=> ?_⟩
 · have t:a < f a:=qy (l a m).1 fun h=> d.ne (c m p (h.symm.trans r.symm))
   have v:a < f b:=qy (l b n).1 fun h=> g.ne' (c n p (h.symm.trans r.symm))
   rcases qv (f a) (f b) with i|i
   · obtain⟨w,j,k⟩:=zw g.le (o.mono (Set.Icc_subset_Icc_left d.le)) ⟨r.symm▸t.le,i⟩
     exact(d.trans_le j.1).ne (c m ⟨d.le.trans j.1,j.2⟩ k.symm)
   · obtain⟨w,j,k⟩:=jL d.le (o.mono (Set.Icc_subset_Icc_right g.le)) ⟨r.symm▸v.le,i⟩
     exact(j.2.trans_lt g).ne (c ⟨j.1,j.2.trans g.le⟩ n k)
 · have t:f a<b:=qy (l a m).2 fun h=> d.ne (c m p (h.trans q.symm))
   have v:f b<b:=qy (l b n).2 fun h=> g.ne' (c n p (h.trans q.symm));rcases qv (f a) (f b) with i|i
   · obtain⟨w,j,k⟩:=zw d.le (o.mono (Set.Icc_subset_Icc_right g.le)) ⟨i,q.symm▸v.le⟩
     exact(j.2.trans_lt g).ne (c ⟨j.1,j.2.trans g.le⟩ n k)
   · obtain⟨w,j,k⟩:=jL g.le (o.mono (Set.Icc_subset_Icc_left d.le)) ⟨i,q.symm▸t.le⟩
     exact(d.trans_le j.1).ne (c m ⟨d.le.trans j.1,j.2⟩ k.symm)
private theorem z2 {a b : qa} {m : zY a b} {u : qd a b} (s : qK m u) :
 (u : qa) = a ∨ (u : qa) = b := by
 by_contra h
 have n:a<u.1:=qy u.2.1 fun he=>h (zA he.symm);have l:u.1<b:=qy u.2.2 fun he=>h (z1 he)
 have p:a≤b:=(n.trans l).le;let q:qd a b:=⟨a,qE a,p⟩;let o:qd a b:=⟨b,p,qE b⟩
 let r (x:qa):qd a b:=⟨max a (min b x),qp _ _,q4 p (ql _ _)⟩
 have d:Continuous r:=qi (qe.max (qe.min zP)) _
 have c : ∀(x:qa) (B:x∈qd a b),r x=⟨x,B⟩:=fun x B=>
  qb (by simp[r,min_eq_right B.2,max_eq_right B.1])
 by_cases t:(m (q,o):qa)≤u.1
 · have C:zd (fun x:qa=>(m (r x,o):qa)) (qd a u.1):=(qc.comp (m.continuous.comp
    (d.prodMk qe))).continuousOn
   obtain⟨x,B,E⟩:=zw n.le C
    ⟨by change (m (r a,o)).1≤u.1;rw[c a ⟨qE a,p⟩];exact t,
        by rw[c u.1 u.2,(s.2 o).1];exact l.le⟩
   have A:x∈qd a b:=⟨B.1,B.2.trans l.le⟩;have K:m (⟨x,A⟩,o)=u:=qb (by simpa[c x A] using E)
   let Lb (z:qa):qa:=(m (o,r z):qa)
   have L:zd Lb (qd a b):=(qc.comp (m.continuous.comp (qe.prodMk d))).continuousOn
   have H:InjOn Lb (qd a b):=fun i g j f v=>by
    have k:m (o,⟨i,g⟩)=m (o,⟨j,f⟩):=qb (by simpa[Lb,c i g,c j f] using v)
    have:=qq (fun w=>m (⟨x,A⟩,w)) k;simp only[←s.1,K,(s.2 _).1] at this;exact qq qn this
   exact(z7 L H (fun z _=>(m (o,r z)).2) n l).2
    (by simp[Lb,c u.1 u.2,(s.2 o).2,o])
 · have C:zd (fun y:qa=>(m (q,r y):qa)) (qd u.1 b):=(qc.comp (m.continuous.comp
    (qe.prodMk d))).continuousOn
   obtain⟨y,M,F⟩:=zw l.le C
    ⟨by simpa[c u.1 u.2,(s.2 q).2,q] using n.le,
        by simpa[c b ⟨p,le_refl b⟩,o] using (qH t).le⟩
   have D:y∈qd a b:=⟨n.le.trans M.1,M.2⟩;have J:m (q,⟨y,D⟩)=u:=qb (by simpa[c y D] using F)
   let Ra (z:qa):qa:=(m (r z,q):qa)
   have G:zd Ra (qd a b):=(qc.comp (m.continuous.comp (d.prodMk qe))).continuousOn
   have I:InjOn Ra (qd a b):=fun i g j f v=>by
    have k:m (⟨i,g⟩,q)=m (⟨j,f⟩,q):=qb (by simpa[Ra,c i g,c j f] using v)
    have:=qq (fun w=>m (w,⟨y,D⟩)) k;simp only[s.1,J,(s.2 _).2] at this;exact qq qn this
   exact(z7 G I (fun z _=>(m (r z,q)).2) n l).1
    (by simp[Ra,c u.1 u.2,(s.2 q).1,q])
private theorem submonoid_unit_endpoints' {a b : qa} {m : zY a b} (C : ∀ x y z,
 m (m (x, y), z) = m (x, m (y, z))) {S : Set (qd a b)}
 (A : IsCompact S) (l : IsPreconnected S) {e : qd a b} (u : e ∈ S)
 (s : ∀ x ∈ S, ∀ y ∈ S, m (x, y) ∈ S) (j : ∀ x ∈ S, m (e, x) = x ∧ m (x, e) = x) :
 (∀ x ∈ S, (e : qa) ≤ x) ∨ (∀ x ∈ S, (x : qa) ≤ e) := by
 let T:Set qa:=qn '' S;have n:IsCompact T:=A.image qc;have q:T.Nonempty:=⟨e.1,e,u,rfl⟩
 have k:IsPreconnected T:=l.image _ qc.continuousOn;let c:=sInf T;let d:=sSup T
 have g:T=qd c d:=Subset.antisymm (fun x o=>⟨csInf_le n.bddBelow o,kG n.bddAbove o⟩)
  (k.Icc_subset (n.sInf_mem q) (n.sSup_mem q))
 have h : ∀x:qd a b,x.1∈qd c d→x∈S:=fun x o=>by
  rw[←g] at o;rcases o with ⟨y,hy,v⟩;exact qb v▸hy
 have t:qd c d⊆qd a b:=fun r hr=>by
  rw[←g] at hr;rcases hr with ⟨y,_,rfl⟩;exact y.2
 let f (x:qd c d):qd a b:=⟨x.1,t x.2⟩;have i:Continuous f:=qi qc _
 let m' : zY c d:=
  { toFun := fun p => ⟨(m (f p.1, f p.2) : qa),
      let D:(m (f p.1,f p.2):qa)∈T:=⟨_,s _ (h _ p.1.2) _ (h _ p.2.2),rfl⟩
      g.subset D⟩
    continuous_toFun:=qi
      (qc.comp (m.continuous.comp ((i.comp qD).prodMk (i.comp qz)))) _}
 have w:e.1∈qd c d:=by rw[←g];exact⟨e,u,rfl⟩
 have B:qK m' ⟨e.1,w⟩:=by
  refine⟨fun x y z=>qb ?_,fun x=>⟨qb ?_,qb ?_⟩⟩
  · change (m (f (m' (x,y)),f z):qa)=(m (f x,f (m' (y,z))):qa);exact qq qn (C (f x) (f y) (f z))
  · change (m (e,f x):qa)=x.1;exact qq qn (j (f x) (h (f x) x.2)).1
  · change (m (f x,e):qa)=x.1;exact qq qn (j (f x) (h (f x) x.2)).2
 rcases z2 B with E|F
 · left;intro x o;have:x.1∈qd c d:=g▸⟨x,o,rfl⟩;linarith [this.1]
 · right;intro x o;have:x.1∈qd c d:=g▸⟨x,o,rfl⟩;linarith [this.2]
private theorem j5 {a b : qa} (i : a < b) (m : zY a b) (u : qd a b)
 (q : qK m u) (j : ∀ x, ∃ y, m (x, y) = u ∧ m (y, x) = u) : False := by
 let k:qd a b:=⟨a,qE a,i.le⟩;let l:qd a b:=⟨b,i.le,qE b⟩
 have B : ∀g:qd a b,(m (g,k):qa)=b→(m (g,l):qa)=a→False:=
  fun g F T=>by
   let f (x:qa):qa:=(m (g,⟨max a (min b x),qp _ _,q4 i.le (ql _ _)⟩):qa)-x
   have X:zd f (qd a b):=((qc.comp (m.continuous.comp (qe.prodMk (qi
    (qe.max (qe.min zP)) _)))).sub
    zP).continuousOn
   have a1:0 ≤ f a:=by
    have Z:(⟨max a (min b a),qp _ _,q4 i.le (ql _ _)⟩ :
     qd a b)=k:=qb (by simp[min_eq_right i.le,k])
    dsimp[f];rw[Z,F];linarith
   have V:f b≤0:=by
    have W:(⟨max a (min b b),qp _ _,q4 i.le (ql _ _)⟩ :
     qd a b)=l:=qb (by simp[max_eq_right i.le,l])
    dsimp[f];rw[W,T];linarith
   obtain⟨p,A,O⟩:=jL i.le X ⟨V,a1⟩
   have R:m (g,⟨p,A⟩)=⟨p,A⟩:=qb (by
    have U:(⟨max a (min b p),qp _ _,q4 i.le (ql _ _)⟩ : qd a b)=⟨p,A⟩:=
     qb (by simp[min_eq_right A.2,max_eq_right A.1])
    dsimp[f] at O;rw[U] at O;linarith)
   have Q:g=u:=by
    have o:m (g,⟨p,A⟩)=m (u,⟨p,A⟩):=R.trans (q.2 _).1.symm;obtain⟨pi,S,_⟩:=j ⟨p,A⟩
    have h3:=qq (fun w=>m (w,pi)) o;simpa[q.1,S,(q.2 _).2] using h3
   rw[Q,(q.2 k).1] at F;exact i.ne F
 rcases z2 q with M|N
 · have E:u=k:=qb M
   obtain⟨bi,Y,_⟩:=j l
   have P:(m (l,k):qa)=b:=by rw[←E,(q.2 l).2]
   have o:(m (l,bi):qa)=a:=by rw[Y,M]
   have v:bi=l:=by
    by_contra J
    have D:bi.1<b:=qy bi.2.2 (fun h=>J (qb h))
    have H:a<bi.1:=qy bi.2.1 (fun h=>by
     have:bi=k:=qb h.symm;rw[this] at o;exact i.ne (o.symm.trans P))
    obtain⟨gi,_,I⟩:=j l;let L (z:qa):qa:=(m (l,⟨max a (min b z),qp _ _,q4 i.le (ql _ _)⟩):qa)
    have G:InjOn L (qd a b):=fun r d s c C=>by
     have n:m (l,⟨r,d⟩)=m (l,⟨s,c⟩):=qb (by
      simpa[L,min_eq_right d.2,max_eq_right d.1,qh c.2,qf c.1] using C)
     have:=qq (fun w=>m (gi,w)) n;simp only[←q.1,I,(q.2 _).1] at this;exact qq qn this
    have K:zd L (qd a b):=(qc.comp (m.continuous.comp (qe.prodMk (qi
     (qe.max (qe.min zP)) _)))).continuousOn
    exact(z7 K G (fun z _=>(m _).2) H D).1
     (by simpa[L,min_eq_right bi.2.2,max_eq_right bi.2.1] using o)
   rw[v] at o;exact B l P o
 · have E:u=l:=qb N
   obtain⟨ai,a0,_⟩:=j k
   have P:(m (k,l):qa)=a:=by rw[←E,(q.2 k).2]
   have o:(m (k,ai):qa)=b:=by rw[a0,N]
   have t:ai=k:=by
    by_contra J
    have H:a<ai.1:=qy ai.2.1 (fun h=>J (qb h.symm))
    have D:ai.1<b:=qy ai.2.2 (fun h=>by
     have:ai=l:=qb h;rw[this] at o;exact i.ne (P.symm.trans o))
    obtain⟨gi,_,I⟩:=j k;let L (z:qa):qa:=(m (k,⟨max a (min b z),qp _ _,q4 i.le (ql _ _)⟩):qa)
    have G:InjOn L (qd a b):=fun r d s c C=>by
     have n:m (k,⟨r,d⟩)=m (k,⟨s,c⟩):=qb (by
      simpa[L,min_eq_right d.2,max_eq_right d.1,qh c.2,qf c.1] using C)
     have:=qq (fun w=>m (gi,w)) n;simp only[←q.1,I,(q.2 _).1] at this;exact qq qn this
    have K:zd L (qd a b):=(qc.comp (m.continuous.comp (qe.prodMk (qi
     (qe.max (qe.min zP)) _)))).continuousOn
    exact(z7 K G (fun z _=>(m _).2) H D).2
     (by simpa[L,min_eq_right ai.2.2,max_eq_right ai.2.1] using o)
   rw[t] at o;exact B k o P
private theorem xJ {a b : qa} (_ : a < b) {m : zY a b} {u : qd a b} (P : qK m u) (V : zD m) :
 ∃! z : qd a b, qA m z := by
 let J (x:qd a b):Set (qd a b):=Set.range fun y=>m (x,y)
 have Q : ∀x,IsCompact (J x):=fun x=> isCompact_range (m.continuous.comp (qe.prodMk zP))
 have Y:Directed (· ⊇ ·) J:=fun n A=>⟨m (n,A),
  by rintro _ ⟨y,rfl⟩;exact⟨m (A,y),(P.1 n A y).symm⟩,
  by rintro _ ⟨y,rfl⟩;exact⟨m (n,y),by dsimp;rw[V n A,P.1 A n y]⟩⟩
 have hK:(⋂ x,J x).Nonempty:=
  @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _ ⟨u⟩ J Y
   (fun x=>⟨m (x,u),u,rfl⟩) Q (fun x=>(Q x).isClosed)
 obtain⟨f,l⟩:=hK
 have k : ∀z ∈ ⋂ x,J x,J z = ⋂ x,J x:=fun z hz=>Subset.antisymm
  (by rintro _ ⟨y,rfl⟩;rw[mem_iInter];intro x
      obtain⟨r,hr⟩:=mem_iInter.mp hz x
      exact⟨m (r,y),by dsimp at hr ⊢;rw[←P.1,hr]⟩)
  (fun w hw=>mem_iInter.mp hw z)
 obtain⟨r,hr⟩:f∈J (m (f,f)):=mem_iInter.mp l (m (f,f));let e:qd a b:=m (f,r)
 have B:e ∈ ⋂ x,J x:=k f l▸⟨r,rfl⟩
 have hze:m (f,e)=f:=by dsimp[e];rw[←P.1];exact hr
 have j : ∀w ∈ ⋂ x,J x,m (e,w)=w∧m (w,e)=w:=fun w hw=>by
  obtain⟨t,rfl⟩:w∈J f:=(k f l).symm▸hw
  have S:m (e,m (f,t))=m (f,t):=by rw[←P.1,V e f,hze]
  exact⟨S,(V _ e).trans S⟩
 have M : ∀G ∈ ⋂ x,J x,∀E ∈ ⋂ x,J x,m (G,E) ∈ ⋂ x,J x:=fun G U E _=>k G U▸⟨E,rfl⟩
 have I : ∀w ∈ ⋂ x,J x,∃v ∈ ⋂ x,J x,m (w,v)=e∧m (v,w)=e:=fun w hw=>by
  obtain⟨s,hs⟩:e∈J w:=(k w hw).symm▸B;refine⟨m (e,s),k e B▸⟨s,rfl⟩,?_,?_⟩
  · dsimp at hs;rw[←P.1,(j w hw).2,hs]
  · dsimp at hs;rw[V,←P.1,(j w hw).2,hs]
 have D : ∀w ∈ ⋂ x,J x,w=e:=by
  by_contra a2
  obtain⟨F,R,hwne⟩ : ∃w ∈ ⋂ x,J x,w≠e:=by
   by_contra Z
   exact a2 fun w hw=>Classical.not_not.mp fun a5=>Z ⟨w,hw,a5⟩
  let T:Set qa:=qn '' (⋂ x,J x);have a4:IsCompact (⋂ x,J x):=k f l▸Q f
  have N:IsPreconnected (⋂ x,J x):=by
   rw[←k f l];have:PreconnectedSpace (qd a b):=Subtype.preconnectedSpace isPreconnected_Icc
   exact isPreconnected_range (by fun_prop)
  have K:IsCompact T:=a4.image qc;have H:IsPreconnected T:=N.image _ qc.continuousOn
  let c:=sInf T;let d:=sSup T
  have i:T=qd c d:=Subset.antisymm (fun x hx=>⟨csInf_le K.bddBelow hx,kG K.bddAbove hx⟩)
   (H.Icc_subset (K.sInf_mem ⟨e.1,e,B,rfl⟩) (K.sSup_mem ⟨e.1,e,B,rfl⟩))
  have a3:c<d:=by
   have L:e.1∈qd c d:=i▸⟨e,B,rfl⟩;have X:F.1∈qd c d:=i▸⟨F,R,rfl⟩;have:F.1≠e.1:=fun h=>hwne (qb h)
   rcases lt_or_gt_of_ne this with h|h<;>linarith [L.1,L.2,X.1,X.2]
  have o : ∀x:qd a b,x.1∈qd c d→x ∈ ⋂ y,J y:=fun x hx=>by
   rw[←i] at hx;rcases hx with ⟨y,hy,a0⟩;exact qb a0▸hy
  have W:qd c d⊆qd a b:=fun q hq=>by
   rw[←i] at hq;rcases hq with ⟨y,_,rfl⟩;exact y.2
  let g (x:qd c d):qd a b:=⟨x.1,W x.2⟩;have O:Continuous g:=qi qc _
  let m' : zY c d:=
   { toFun := fun p => ⟨(m (g p.1, g p.2) : qa),
       let hM:(m (g p.1,g p.2):qa)∈T:=⟨_,M _ (o _ p.1.2) _ (o _ p.2.2),rfl⟩
       i.subset hM⟩
     continuous_toFun:=qi (qc.comp
       (m.continuous.comp ((O.comp qD).prodMk (O.comp qz)))) _}
  have L:e.1∈qd c d:=by rw[←i];exact⟨e,B,rfl⟩
  refine j5 a3 m' ⟨e.1,L⟩ ⟨fun x y z=>qb (by
   change (m (m (g x,g y),g z)).1=(m (g x,m (g y,g z))).1
   exact qq qn (P.1 (g x) (g y) (g z))),
   fun x=>⟨qb (by
    change (m (e,g x)).1=x.1
    exact qq qn (j (g x) (o (g x) x.2)).1),
    qb (by
     change (m (g x,e)).1=x.1
     exact qq qn (j (g x) (o (g x) x.2)).2)⟩⟩
   (fun x=> ?_)
  obtain⟨v,hv,S,h2⟩:=I (g x) (o (g x) x.2)
  have a1:v.1∈qd c d:=by rw[←i];exact⟨v,hv,rfl⟩
  exact⟨⟨v.1,a1⟩,qb (by change (m (g x,v)).1=e.1;exact qq qn S),
   qb (by change (m (v,g x)).1=e.1;exact qq qn h2)⟩
 have C:qA m e:=fun x=>by
  have S:m (e,x)=e:=D _ (k e B▸⟨x,rfl⟩);exact⟨S,(V x e).trans S⟩
 exact⟨e,C,fun w hw=>vx hw C⟩
private def xm {a b : qa} (m : zY a b) (u x : qd a b) : ℕ → qd a b
  | 0 => u
  | n + 1 => m (x, xm m u x n)
private theorem v3 {a b : qa} {m : zY a b} {u : qd a b} (c : qK m u)
    (x : qd a b) : ∀ p q, xm m u x (p + q) = m (xm m u x p, xm m u x q)
  | 0, _ => by simp [xm, (c.2 _).1]
  | p + 1, q => by rw [Nat.succ_add, xm, v3 c x p q, xm, c.1]
private theorem jN {a b : qa} {m : zY a b} {u : qd a b} (c : qK m u) (x : qd a b) :
    xm m u x 1 = x := (c.2 x).2
private theorem Qh {a b : qa} {m : zY a b} {u : qd a b} (c : qK m u)
 (x : qd a b) (n : ℕ) : xm m u x (n + 1) = m (xm m u x n, x) := by
 rw[v3 c x n 1,jN c]
private theorem x9 {m : zY 0 1} (K : qK m i1) (hz : qA m i0)
 {e : qI} (s : ∀ x : qI, x.1 ≤ e.1 → m (e, x) = x ∧ m (x, e) = x)
 (u : ∀ x y : qI, x.1 ≤ e.1 → y.1 ≤ e.1 → (m (x, y)).1 ≤ e.1)
 {a c : qI} (U : a.1 ≤ e.1) (C : c.1 ≤ e.1) (J : m (a, c) = e) : a = e ∧ c = e := by
  suffices hce:c=e by
    refine⟨?_,hce⟩;calc a=m (a,e):=(s a U).2.symm
      _=m (a,c):=by rw[hce]
      _=e:=J
  by_contra S
  have L:c.1<e.1:=qy C (fun h=>S (qb h));have B:0<e.1:=jE c.2.1 L
  have q:StrictMonoOn (fun x:qa=>(m (c,xA (max 0 (min e.1 x))
      (qp _ _) (q4 qx ((ql _ _).trans e.2.2))):qa))
      (qd 0 e.1):=by
    let g (x:qa):qa:=(m (c,xA (max 0 (min e.1 x)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))):qa)
    have Y:zd g (qd 0 e.1):=(qc.comp (m.continuous.comp (qe.prodMk (qi
        (qe.max (qe.min zP)) _)))).continuousOn
    have Q:InjOn g (qd 0 e.1):=fun t b p d F=>by
      let y₁:qI:=⟨t,b.1,b.2.trans e.2.2⟩;let y₂:qI:=⟨p,d.1,d.2.trans e.2.2⟩
      have R:m (c,y₁)=m (c,y₂):=qb (by
        simpa[g,xA,min_eq_right b.2,max_eq_right b.1,qh d.2,qf d.1,y₁,y₂] using F)
      have:=qq (fun w=>m (a,w)) R;simp only[←K.1,J,(s y₁ b.2).1,(s y₂ d.2).1] at this
      exact qq qn this
    have a1:g 0=0:=by
      have W:xA (max 0 (min e.1 0)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))=i0:=
        qb (by simp[xA,i0,min_eq_right B.le])
      dsimp[g];rw[W,(hz c).2];rfl
    have a7:g e.1=c.1:=by
      simpa[g,xA,max_eq_right B.le] using qq qn (s c C).2
    intro t b p d D;by_contra T
    have a0:g p < g t:=qy (q9 T) (fun h=>D.ne (Q b d h.symm))
    have Z:g 0 ≤ g p:=by rw[a1];exact(m _).2.1
    obtain⟨w',H,N⟩:=zw b.1 (Y.mono (Set.Icc_subset_Icc_right b.2)) ⟨Z,a0.le⟩
    exact(H.2.trans_lt D).ne (Q ⟨H.1,H.2.trans b.2⟩ d N)
  have i : ∀x:qI,x.1≤e.1 → ∀n,(xm m e x n).1≤e.1:=by
    intro x hx n;induction n with
    | zero=>exact qE _
    | succ n ih=>exact u x _ hx ih
  have o : ∀n,m (xm m e a n,xm m e c n)=e:=by
    intro n;induction n with
    | zero=>exact(s e (qE _)).1
    | succ n ih=>
      have I:xm m e a (n+1)=m (xm m e a n,a):=by
        clear ih;induction n with
        | zero=>exact((s a U).2).trans (s a U).1.symm
        | succ k ihk=>simp only[xm,K.1,←ihk]
      rw[I,xm,K.1,←K.1 a c,J,(s _ (i c C n)).1,ih]
  have v:Antitone (fun n=>(xm m e c n).1):=antitone_nat_of_succ_le fun n=>by
    induction n with
    | zero=>simpa[xm,(s c C).2] using C
    | succ n ih=>
      have h1:=i c C (n+1);have h2:=i c C n;rcases q3 ih with F|D
      · have P:xm m e c (n+1)=xm m e c n:=qb F
        change (m (c,xm m e c (n+1))).1≤(m (c,xm m e c n)).1;rw[P]
      · have:=q ⟨(xm m e c (n+1)).2.1,h1⟩ ⟨(xm m e c n).2.1,h2⟩ D
        have a6:xA (max 0 (min e.1 (xm m e c (n+1)).1)) (qp _ _)
            (q4 qx ((ql _ _).trans e.2.2))=xm m e c (n+1):=
          qb (by simp[xA,min_eq_right h1,max_eq_right (xm m e c (n+1)).2.1])
        have a5:xA (max 0 (min e.1 (xm m e c n).1)) (qp _ _)
            (q4 qx ((ql _ _).trans e.2.2))=xm m e c n:=
          qb (by simp[xA,min_eq_right h2,max_eq_right (xm m e c n).2.1])
        dsimp at this;rw[a6,a5] at this;exact this.le
  obtain⟨c_lim,hclim⟩ : ∃l,Tendsto (fun n=>xm m e c n) q6 (nhds l):=by
    have E:BddBelow (Set.range fun n=>(xm m e c n).1):=⟨0,by rintro _ ⟨n,rfl⟩;exact(xm m e c n).2.1⟩
    have ht:=tendsto_atTop_ciInf v E;have V:0 ≤ ⨅ n,(xm m e c n).1:=le_ciInf fun n=>(xm m e c n).2.1
    have X:(⨅ n,(xm m e c n).1)≤1:=(ciInf_le E 0).trans e.2.2;exact⟨⟨_,V,X⟩,x1.mpr ht⟩
  obtain⟨a_lim,_,φ,j,A⟩:=isCompact_univ.tendsto_subseq (fun n=>Set.mem_univ (xm m e a n))
  have a2:Tendsto (fun k=>m (xm m e a (φ k),xm m e c (φ k))) q6 (nhds (m (a_lim,c_lim))):=
    m.continuous.continuousAt.tendsto.comp (A.prodMk_nhds (hclim.comp j.tendsto_atTop))
  have M:Tendsto (fun k=>m (xm m e a (φ k),xm m e c (φ k)))
      q6 (nhds e):=(z3 (x:=e) (f:=q6)).congr fun k=>(o (φ k)).symm
  have G:m (a_lim,c_lim)=e:=xk a2 M;have a3 : ∀n,xm m e c (n+1)=m (xm m e c n,c):=fun n=>by
    induction n with
    | zero=>exact((s c C).2).trans (s c C).1.symm
    | succ k ihk=>simp only[xm,K.1,←ihk]
  have r : ∀n,m (xm m e a n,xm m e c (n+1))=c:=fun n=>by
    rw[a3,←K.1,o,(s c C).1]
  have a4:Tendsto (fun k=>m (xm m e a (φ k),xm m e c (φ k+1))) q6 (nhds (m (a_lim,c_lim))):=
    m.continuous.continuousAt.tendsto.comp (A.prodMk_nhds (((xD 1).mpr hclim).comp j.tendsto_atTop))
  have O:Tendsto (fun k=>m (xm m e a (φ k),xm m e c (φ k+1)))
      q6 (nhds c):=(z3 (x:=c) (f:=q6)).congr fun k=>(r (φ k)).symm
  exact S ((xk O a4).trans G)
private theorem xO {m : zY 0 1} (d : qK m i1) (s : qA m i0) {e : qI} (he : m (e, e) = e) :
 (∀ x : qI, x.1 ≤ e.1 → m (e, x) = x ∧ m (x, e) = x) ∧
 (∀ x : qI, e.1 ≤ x.1 → m (e, x) = e ∧ m (x, e) = e) := by
 let S:Set qI:=Set.range fun x=>m (e,m (x,e))
 have X:IsCompact S:=isCompact_range (m.continuous.comp (qe.prodMk
  (m.continuous.comp (zP.prodMk qe))))
 have n:IsPreconnected S:=by
  dsimp[S];rw[←Set.image_univ];exact isPreconnected_univ.image _ (by fun_prop)
 have Q:e∈S:=⟨i1,by dsimp;rw[(d.2 e).1,he]⟩;have L:i0∈S:=⟨i0,by dsimp;rw[(s e).1,(s e).2]⟩
 have b : ∀y∈S,m (e,y)=y∧m (y,e)=y:=by
  rintro _ ⟨x,rfl⟩;exact⟨by rw[←d.1,he],by rw[d.1,d.1 x e e,he]⟩
 have u : ∀y₁∈S,∀y₂∈S,m (y₁,y₂)∈S:=fun y₁ D y₂ I=>
  ⟨m (y₁,y₂),by dsimp;rw[d.1 y₁ y₂ e,(b y₂ I).2,←d.1 e y₁ y₂,(b y₁ D).1]⟩
 have N : ∀y∈S,y.1≤e.1:=by
  rcases submonoid_unit_endpoints' d.1 X n Q u b with h|h
  · have Y:e.1≤0:=h i0 L
    have:e=i0:=qb (qZ Y e.2.1);rintro y ⟨x,rfl⟩;change (m (e,m (x,e))).1≤e.1;rw[this,(s _).1]
  · exact h
 have f : ∀y:qI,y∈S↔y.1≤e.1:=fun y=>⟨N y,fun hy=>by
  have:y.1∈qn '' S:=(n.image _ qc.continuousOn).Icc_subset ⟨i0,L,rfl⟩ ⟨e,Q,rfl⟩ ⟨y.2.1,hy⟩
  rcases this with ⟨w,hw,U⟩;exact qb U▸hw⟩
 have G : ∀x:qI,x.1≤e.1→m (e,x)=x∧m (x,e)=x:=fun x hx=>b x ((f x).mpr hx)
 have v : ∀x y:qI,x.1≤e.1→y.1≤e.1→(m (x,y)).1≤e.1:=
  fun x y hx hy=>(f _).mp (u x ((f x).mpr hx) y ((f y).mpr hy))
 have P : ∀x:qI,(m (e,x)).1≤e.1:=fun x=>by
  by_contra E;have q:e.1<(m (e,x)).1:=qH E;let M:=m (e,x)
  have K:m (e,M)=M:=by dsimp[M];rw[←d.1,he]
  let g (t:qa):qa:=(m (xA (max 0 (min e.1 t)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2)),M):qa)
  have k:zd g (qd 0 e.1):=(qc.comp (m.continuous.comp ((qi (qe.max (qe.min zP)) _).prodMk
   qe))).continuousOn
  obtain⟨a,o,a0⟩:=zw e.2.1 k ⟨by
   have j:xA (max 0 (min e.1 0)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))=i0:=
    qb (by simp[xA,i0,min_eq_right e.2.1])
   change g 0≤e.1;dsimp[g];rw[j,(s M).1];exact e.2.1,
   by
    have B:xA (max 0 (min e.1 e.1)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))=e:=
     qb (by simp[xA,max_eq_right e.2.1])
    dsimp[g];rw[B,K];exact q.le⟩
  let aI:qI:=⟨a,o.1,o.2.trans e.2.2⟩
  have A:m (aI,M)=e:=qb (by
   simpa[g,xA,min_eq_right o.2,max_eq_right o.1,aI] using a0)
  let c:qI:=m (M,e);have p:c.1≤e.1:=(f c).mp ⟨x,(d.1 e x e).symm⟩
  have l:m (aI,c)=e:=by change m (aI,m (M,e))=e;rw[←d.1,A,he]
  have W:aI=e:=(x9 d s G v o.2 p l).1;rw[W,K] at A;exact q.ne (qq qn A).symm
 have O : ∀x:qI,(m (x,e)).1≤e.1:=fun x=>by
  by_contra E;have q:e.1<(m (x,e)).1:=qH E;let M:=m (x,e)
  have J:m (M,e)=M:=by dsimp[M];rw[d.1,he]
  let g (t:qa):qa:=(m (M,xA (max 0 (min e.1 t)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))):qa)
  have k:zd g (qd 0 e.1):=(qc.comp (m.continuous.comp (qe.prodMk (qi
   (qe.max (qe.min zP)) _)))).continuousOn
  obtain⟨c,p,R⟩:=zw e.2.1 k ⟨by
   have j:xA (max 0 (min e.1 0)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))=i0:=
    qb (by simp[xA,i0,min_eq_right e.2.1])
   change g 0≤e.1;dsimp[g];rw[j,(s M).2];exact e.2.1,
   by
    have B:xA (max 0 (min e.1 e.1)) (qp _ _) (q4 qx ((ql _ _).trans e.2.2))=e:=
     qb (by simp[xA,max_eq_right e.2.1])
    dsimp[g];rw[B,J];exact q.le⟩
  let cI:qI:=⟨c,p.1,p.2.trans e.2.2⟩
  have C:m (M,cI)=e:=qb (by
   simpa[g,xA,min_eq_right p.2,max_eq_right p.1,cI] using R)
  let a:qI:=m (e,M);have o:a.1≤e.1:=(f a).mp ⟨x,rfl⟩
  have l:m (a,cI)=e:=by change m (m (e,M),cI)=e;rw[d.1,C,he]
  have V:cI=e:=(x9 d s G v o p.2 l).2;rw[V,J] at C;exact q.ne (qq qn C).symm
 refine⟨G,fun x hx=>⟨?_,?_⟩⟩
 · let g (t:qa):qa:=(m (xA (max 0 (min 1 t)) (qp _ _) (q4 qx (ql _ _)),x):qa)
   have k:zd g (qd 0 1):=(qc.comp (m.continuous.comp ((qi (qe.max (qe.min zP)) _).prodMk
    qe))).continuousOn
   obtain⟨r,i,F⟩:=zw qx k ⟨by
    have j:xA (max 0 (min 1 0)) (qp _ _) (q4 qx (ql _ _))=i0:=qb (by simp[xA,i0])
    change g 0≤e.1;dsimp[g];rw[j,(s x).1];exact e.2.1,
    by
     have H:xA (max 0 (min 1 1)) (qp _ _) (q4 qx (ql _ _))=i1:=qb (by simp[xA,i1])
     dsimp[g];rw[H,(d.2 x).1];exact hx⟩
   have T:m (⟨r,i⟩,x)=e:=qb (by
    simpa[g,xA,min_eq_right i.2,max_eq_right i.1] using F)
   let a:=m (e,⟨r,i⟩);let c:=m (e,x);have o:a.1≤e.1:=P ⟨r,i⟩;have p:c.1≤e.1:=P x
   have l:m (a,c)=e:=calc m (a,c)=m (m (a,e),x):=(d.1 a e x).symm
    _=m (a,x):=by rw[(G a o).2]
    _=m (e,m (⟨r,i⟩,x)):=d.1 e ⟨r,i⟩ x
    _=e:=by rw[T,he]
   exact(x9 d s G v o p l).2
 · let g (t:qa):qa:=(m (x,xA (max 0 (min 1 t)) (qp _ _) (q4 qx (ql _ _))):qa)
   have k:zd g (qd 0 1):=(qc.comp (m.continuous.comp (qe.prodMk (qi
    (qe.max (qe.min zP)) _)))).continuousOn
   obtain⟨r,i,F⟩:=zw qx k ⟨by
    have j:xA (max 0 (min 1 0)) (qp _ _) (q4 qx (ql _ _))=i0:=qb (by simp[xA,i0])
    change g 0≤e.1;dsimp[g];rw[j,(s x).2];exact e.2.1,
    by
     have H:xA (max 0 (min 1 1)) (qp _ _) (q4 qx (ql _ _))=i1:=qb (by simp[xA,i1])
     dsimp[g];rw[H,(d.2 x).2];exact hx⟩
   have Z:m (x,⟨r,i⟩)=e:=qb (by
    simpa[g,xA,min_eq_right i.2,max_eq_right i.1] using F)
   let a:=m (x,e);let c:=m (⟨r,i⟩,e);have o:a.1≤e.1:=O x;have p:c.1≤e.1:=O ⟨r,i⟩
   have l:m (a,c)=e:=calc
    m (a,c)=m (x,m (e,m (⟨r,i⟩,e))):=by dsimp[a,c];simp[d.1]
    _=m (x,m (⟨r,i⟩,e)):=by rw[(G c p).1]
    _=m (m (x,⟨r,i⟩),e):=(d.1 _ _ _).symm
    _=e:=by rw[Z,he]
   exact(x9 d s G v o p l).1
private theorem zU {m : zY 0 1} (b : qK m i1) (Z : qA m i0) :
 (∀ x y : qI, (m (x, y)).1 ≤ min x.1 y.1) ∧
 (∀ x y₁ y₂ : qI, y₁.1 ≤ y₂.1 → (m (x, y₁)).1 ≤ (m (x, y₂)).1) ∧
 (∀ s d y : qI, s.1 ≤ d.1 → (m (s, y)).1 ≤ (m (d, y)).1) := by
  have af : ∀v:qI,(m (v,v)).1≤v.1:=fun v=>by
    by_contra M;have B:v.1<(m (v,v)).1:=qH M
    let E:Set qa:={r∈qd v.1 1 | ∃j:r∈qd 0 1,m (⟨r,j⟩,⟨r,j⟩)=⟨r,j⟩}
    have a9:E.Nonempty:=⟨1,⟨v.2.2,qE 1⟩,⟨qx,qE 1⟩,(b.2 i1).1⟩;have ae:zI E:=by
      have:E=qd v.1 1∩{r|(m (xA (max 0 (min 1 r)) (qp _ _)
          (q4 qx (ql _ _)),xA (max 0 (min 1 r)) (qp _ _)
          (q4 qx (ql _ _))):qa)=r}:=by
        ext r;constructor
        · rintro⟨j,o,G⟩
          refine⟨j,?_⟩
          simpa[xA,min_eq_right o.2,max_eq_right o.1] using qq qn G
        · rintro⟨j,G⟩
          have o:r∈qd 0 1:=⟨v.2.1.trans j.1,j.2⟩;refine⟨j,o,qb ?_⟩
          simpa[xA,min_eq_right o.2,max_eq_right o.1] using G
      rw[this];refine isClosed_Icc.inter (jn ?_ zP)
      let cl:qa→qI:=fun r=>xA (max 0 (min 1 r)) (qp _ _) (q4 qx (ql _ _))
      have L:Continuous cl:=qi (qe.max (qe.min zP)) _;exact qc.comp (m.continuous.comp (L.prodMk L))
    let w:=sInf E;have ax:w∈E:=ae.csInf_mem a9 ⟨v.1,fun _ h=>h.1.1⟩;obtain⟨⟨hvw,hw1⟩,hw0,hwid⟩:=ax
    let e:qI:=⟨w,hw0⟩;have p:v.1<e.1:=qy hvw fun h=>by
      have an:v=e:=qb h;exact B.ne (qq qn (an▸hwid)).symm
    obtain⟨h1,_⟩:=xO b Z hwid;have L : ∀x y:qI,x.1≤e.1→y.1≤e.1→(m (x,y)).1≤e.1:=fun x y hx hy=>by
      have:m (e,m (x,y))=m (x,y):=by rw[←b.1,(h1 x hx).1]
      by_contra a2;have J:e.1≤(m (x,y)).1:=(qH a2).le;have ag:=((xO b Z hwid).2 _ J).1
      rw[this] at ag;exact a2 (ag▸qE e.1)
    have H : ∀u:qI,v.1≤u.1→u.1<e.1→u.1<(m (u,u)).1:=fun u ay av=>by
      by_contra J;have ad:(m (u,u)).1≤u.1:=q9 J
      let f (t:qa):qa:=(m (xA (max 0 (min 1 t)) (qp _ _)
        (q4 qx (ql _ _)),xA (max 0 (min 1 t)) (qp _ _)
        (q4 qx (ql _ _))):qa)-t
      have ah:zd f (qd v.1 u.1):=by
        let cl:qa→qI:=fun r=>xA (max 0 (min 1 r)) (qp _ _) (q4 qx (ql _ _))
        have a1:Continuous cl:=qi (qe.max (qe.min zP)) _
        exact((qc.comp (m.continuous.comp (a1.prodMk a1))).sub zP).continuousOn
      obtain⟨r,j,I⟩:=jL ay ah ⟨by
          have ap:xA (max 0 (min 1 u.1)) (qp _ _) (q4 qx (ql _ _))=u:=
            qb (by simp[xA,min_eq_right u.2.2,max_eq_right u.2.1])
          change f u.1≤0;dsimp[f];rw[ap];exact sub_nonpos.mpr ad,
         by
          have aD:xA (max 0 (min 1 v.1)) (qp _ _) (q4 qx (ql _ _))=v:=
            qb (by simp[xA,min_eq_right v.2.2,max_eq_right v.2.1])
          dsimp[f];rw[aD];exact(zH.mpr B).le⟩
      have o:r∈qd 0 1:=⟨v.2.1.trans j.1,j.2.trans u.2.2⟩
      have ar:r∈E:=⟨⟨j.1,j.2.trans u.2.2⟩,o,qb (by
        have al:xA (max 0 (min 1 r)) (qp _ _) (q4 qx (ql _ _))=⟨r,o⟩:=
          qb (by simp[xA,min_eq_right o.2,max_eq_right o.1])
        dsimp[f] at I;rw[al] at I;linarith)⟩
      exact(j.2.trans_lt av).not_ge (csInf_le ⟨v.1,fun _ h=>h.1.1⟩ ar)
    have c : ∀n,v.1≤(xm m i1 v (2^n)).1∧(xm m i1 v (2^n)).1≤e.1 ∧
        (xm m i1 v (2^n)).1≤(xm m i1 v (2^(n+1))).1:=by
      intro n;have V:v.1≤(xm m i1 v (2^n)).1∧(xm m i1 v (2^n)).1≤e.1:=by
        induction n with
        | zero=>rw[pow_zero,jN b];exact⟨qE _,p.le⟩
        | succ k ih=>
          have aa:xm m i1 v (2^(k+1))=m (xm m i1 v (2^k),xm m i1 v (2^k)):=by
            rw[Nat.pow_succ,Nat.mul_two,v3 b]
          rw[aa];refine⟨?_,L _ _ ih.2 ih.2⟩
          rcases q3 ih.2 with G|T
          · rw[qb G,hwid];exact p.le
          · exact ih.1.trans (H _ ih.1 T).le
      refine⟨V.1,V.2,?_⟩
      have ab:xm m i1 v (2^(n+1))=m (xm m i1 v (2^n),xm m i1 v (2^n)):=by
        rw[Nat.pow_succ,Nat.mul_two,v3 b]
      rw[ab];rcases q3 V.2 with G|T
      · rw[qb G,hwid]
      · exact(H _ V.1 T).le
    have a4:Monotone (fun n=>(xm m i1 v (2^n)).1):=monotone_nat_of_le_succ fun n=>(c n).2.2
    have a:BddAbove (Set.range fun n=>(xm m i1 v (2^n)).1):=⟨e.1,by rintro _ ⟨n,rfl⟩;exact(c n).2.1⟩
    have ht:=tendsto_atTop_ciSup a4 a
    have aw:0 ≤ ⨆ n,(xm m i1 v (2^n)).1:=(xm m i1 v (2^0)).2.1.trans (le_ciSup a 0)
    have J:(⨆ n,(xm m i1 v (2^n)).1)≤e.1:=ciSup_le fun n=>(c n).2.1;let l:qI:=⟨_,aw,J.trans e.2.2⟩
    have Q:Tendsto (fun n=>xm m i1 v (2^n)) q6 (nhds l):=x1.mpr ht;have a8:m (l,l)=l:=by
      have ak:=m.continuous.continuousAt.tendsto.comp (Q.prodMk_nhds Q)
      have am:Tendsto (fun n=>m (xm m i1 v (2^n),xm m i1 v (2^n)))
          q6 (nhds l):=by
        exact((xD 1).mpr Q).congr fun n=>by
          rw[Nat.pow_succ,Nat.mul_two,v3 b]
      exact xk ak am
    have Y:l=e:=qb (qZ J
      (csInf_le ⟨v.1,fun _ h=>h.1.1⟩ ⟨⟨(c 0).1.trans (le_ciSup a 0),l.2.2⟩,l.2,a8⟩))
    rw[Y] at Q;have K : ∀k,(xm m i1 v (k+1)).1≤e.1:=fun k=>by
      induction k with
      | zero=>simpa[jN b] using p.le
      | succ k ih=>exact L v _ p.le ih
    let seq (n : ℕ):qI:=xm m i1 v (2^(n+1)-1);have S : ∀n,(seq n).1≤e.1:=fun n=>by
      have aF:2≤2^(n+1):=le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
      obtain⟨k,hk⟩ : ∃k,2^(n+1)-1=k+1:=⟨2^(n+1)-2,by omega⟩;dsimp[seq];rw[hk];exact K k
    have X : ∀n,m (v,seq n)=xm m i1 v (2^(n+1)):=fun n=>by
      dsimp[seq];change xm m i1 v (2^(n+1)-1+1)=_
      congr 1;have:1≤2^(n+1):=Nat.one_le_pow _ _ (by norm_num);omega
    obtain⟨r,_,φ,au,ac⟩:=isCompact_univ.tendsto_subseq (fun n=>Set.mem_univ (seq n))
    have az:r.1≤e.1:=le_of_tendsto (qc.continuousAt.tendsto.comp ac) (xt fun k=>S (φ k))
    have ao:m (v,r)=e:=xk (m.continuous.continuousAt.tendsto.comp (z3.prodMk_nhds ac)) (by
        exact(((xD 1).mpr Q).comp au.tendsto_atTop).congr
          fun k=>(X (φ k)).symm)
    exact p.ne (qq qn (x9 b Z h1 L p.le az ao).1)
  have q : ∀x y:qI,(m (x,y)).1≤x.1:=fun x y=>by
    by_contra M;have B:x.1<(m (x,y)).1:=qH M
    let g (t:qa):qa:=(m (x,xA (max 0 (min y.1 t)) (qp _ _) (q4 qx ((ql _ _).trans y.2.2))):qa)
    have D:zd g (qd 0 y.1):=(qc.comp (m.continuous.comp (qe.prodMk (qi
        (qe.max (qe.min zP)) _)))).continuousOn
    obtain⟨v,O,a5⟩:=zw y.2.1 D ⟨by
        have C:xA (max 0 (min y.1 0)) (qp _ _) (q4 qx ((ql _ _).trans y.2.2))=i0:=
          qb (by simp[xA,i0,min_eq_right y.2.1])
        change g 0≤x.1;dsimp[g];rw[C,(Z x).2];exact x.2.1,
       by
        have aA:xA (max 0 (min y.1 y.1)) (qp _ _) (q4 qx ((ql _ _).trans y.2.2))=y:=
          qb (by simp[xA,max_eq_right y.2.1])
        dsimp[g];rw[aA];exact B.le⟩
    let vI:qI:=⟨v,O.1,O.2.trans y.2.2⟩
    have aq:m (x,vI)=x:=qb (by
      simpa[g,xA,min_eq_right O.2,max_eq_right O.1,vI] using a5)
    have F:Antitone (fun n=>(xm m i1 vI (2^n)).1):=antitone_nat_of_succ_le fun n=>by
      rw[Nat.pow_succ,Nat.mul_two,v3 b];exact af _
    have a:BddBelow (Set.range fun n=>(xm m i1 vI (2^n)).1):=
      ⟨0,by rintro _ ⟨n,rfl⟩;exact(xm m i1 vI (2^n)).2.1⟩
    let f:qI:=⟨⨅ n,(xm m i1 vI (2^n)).1,
      le_ciInf fun n=>(xm m i1 vI (2^n)).2.1,(ciInf_le a 0).trans
        (by rw[pow_zero,jN b];exact vI.2.2)⟩
    have A:Tendsto (fun n=>xm m i1 vI (2^n)) q6 (nhds f):=x1.mpr (tendsto_atTop_ciInf F a)
    have N:m (f,f)=f:=xk (m.continuous.continuousAt.tendsto.comp (A.prodMk_nhds A))
      (((xD 1).mpr A).congr fun n=>by
        change xm m i1 _ (2^(n+1))=m (xm m i1 _ (2^n),xm m i1 _ (2^n))
        rw[Nat.pow_succ,Nat.mul_two,v3 b])
    have W:f.1≤y.1:=(ciInf_le a 0).trans (by rw[pow_zero,jN b];exact O.2)
    have R : ∀k,m (x,xm m i1 vI k)=x:=fun k=>by
      induction k with
      | zero=>exact(b.2 x).2
      | succ k ih=>rw[xm,←b.1,aq,ih]
    have a7:m (x,f)=x:=xk (m.continuous.continuousAt.tendsto.comp (z3.prodMk_nhds A))
      ((z3 (x:=x) (f:=q6)).congr fun k=>(R (2^k)).symm)
    have a0:m (f,y)=f:=((xO b Z N).2 y W).1
    have a3:m (x,y)=x:=by rw[←a7,b.1,a0,a7]
    exact B.ne' (qq qn a3)
  have i : ∀x y:qI,(m (x,y)).1≤y.1:=fun x y=>by
    by_contra M;have B:y.1<(m (x,y)).1:=qH M
    let g (t:qa):qa:=(m (xA (max 0 (min x.1 t)) (qp _ _) (q4 qx ((ql _ _).trans x.2.2)),y):qa)
    have D:zd g (qd 0 x.1):=(qc.comp (m.continuous.comp ((qi (qe.max (qe.min zP)) _).prodMk
        qe))).continuousOn
    obtain⟨v,O,a5⟩:=zw x.2.1 D ⟨by
        have C:xA (max 0 (min x.1 0)) (qp _ _) (q4 qx ((ql _ _).trans x.2.2))=i0:=
          qb (by simp[xA,i0,min_eq_right x.2.1])
        change g 0≤y.1;dsimp[g];rw[C,(Z y).1];exact y.2.1,
       by
        have aC:xA (max 0 (min x.1 x.1)) (qp _ _) (q4 qx ((ql _ _).trans x.2.2))=x:=
          qb (by simp[xA,max_eq_right x.2.1])
        dsimp[g];rw[aC];exact B.le⟩
    let vI:qI:=⟨v,O.1,O.2.trans x.2.2⟩
    have aB:m (vI,y)=y:=qb (by
      simpa[g,xA,min_eq_right O.2,max_eq_right O.1,vI] using a5)
    have F:Antitone (fun n=>(xm m i1 vI (2^n)).1):=antitone_nat_of_succ_le fun n=>by
      rw[Nat.pow_succ,Nat.mul_two,v3 b];exact af _
    have a:BddBelow (Set.range fun n=>(xm m i1 vI (2^n)).1):=
      ⟨0,by rintro _ ⟨n,rfl⟩;exact(xm m i1 vI (2^n)).2.1⟩
    let f:qI:=⟨⨅ n,(xm m i1 vI (2^n)).1,le_ciInf fun n=>(xm m i1 vI (2^n)).2.1,
      (ciInf_le a 0).trans (by rw[pow_zero,jN b];exact vI.2.2)⟩
    have A:Tendsto (fun n=>xm m i1 vI (2^n)) q6 (nhds f):=x1.mpr (tendsto_atTop_ciInf F a)
    have N:m (f,f)=f:=xk (m.continuous.continuousAt.tendsto.comp (A.prodMk_nhds A))
      (((xD 1).mpr A).congr fun n=>by
        change xm m i1 _ (2^(n+1))=m (xm m i1 _ (2^n),xm m i1 _ (2^n))
        rw[Nat.pow_succ,Nat.mul_two,v3 b])
    have ai:f.1≤x.1:=(ciInf_le a 0).trans (by rw[pow_zero,jN b];exact O.2)
    have P : ∀k,m (xm m i1 vI k,y)=y:=fun k=>by
      induction k with
      | zero=>exact(b.2 y).1
      | succ k ih=>rw[Qh b,b.1,aB,ih]
    have W:m (f,y)=y:=xk (m.continuous.continuousAt.tendsto.comp (A.prodMk_nhds z3))
      ((z3 (x:=y) (f:=q6)).congr fun k=>(P (2^k)).symm)
    have U:m (x,f)=f:=((xO b Z N).2 x ai).2
    have a3:m (x,y)=y:=by rw[←W,←b.1,U,W]
    exact B.ne' (qq qn a3)
  refine⟨fun x y=>ze (q x y) (i x y),fun x y₁ y₂ hy=> ?_,fun s d y hx=> ?_⟩
  · let g (t:qa):qa:=(m (y₂,xA (max 0 (min 1 t)) (qp _ _) (q4 qx (ql _ _))):qa)
    have D:zd g (qd 0 1):=(qc.comp (m.continuous.comp (qe.prodMk (qi
        (qe.max (qe.min zP)) _)))).continuousOn
    obtain⟨r,j,I⟩:=zw qx D ⟨by
        have C:xA (max 0 (min 1 0)) (qp _ _) (q4 qx (ql _ _))=i0:=qb (by simp[xA,i0])
        change g 0≤y₁.1;dsimp[g];rw[C,(Z y₂).2];exact y₁.2.1,
       by
        have a6:xA (max 0 (min 1 1)) (qp _ _) (q4 qx (ql _ _))=i1:=qb (by simp[xA,i1])
        dsimp[g];rw[a6,(b.2 y₂).2];exact hy⟩
    have aE:m (y₂,⟨r,j⟩)=y₁:=qb (by
      simpa[g,xA,min_eq_right j.2,max_eq_right j.1] using I)
    rw[←aE,←b.1];exact q _ _
  · let g (t:qa):qa:=(m (xA (max 0 (min 1 t)) (qp _ _) (q4 qx (ql _ _)),d):qa)
    have D:zd g (qd 0 1):=(qc.comp (m.continuous.comp ((qi (qe.max (qe.min zP)) _).prodMk
        qe))).continuousOn
    obtain⟨r,j,I⟩:=zw qx D ⟨by
        have C:xA (max 0 (min 1 0)) (qp _ _) (q4 qx (ql _ _))=i0:=qb (by simp[xA,i0])
        change g 0≤s.1;dsimp[g];rw[C,(Z d).1];exact s.2.1,
       by
        have a6:xA (max 0 (min 1 1)) (qp _ _) (q4 qx (ql _ _))=i1:=qb (by simp[xA,i1])
        dsimp[g];rw[a6,(b.2 d).1];exact hx⟩
    have aj:m (⟨r,j⟩,d)=s:=qb (by
      simpa[g,xA,min_eq_right j.2,max_eq_right j.1] using I)
    rw[←aj,b.1];exact i _ _
private theorem xW {m : zY 0 1} (g : qK m i1) (j : qA m i0)
 {e x y : qI} (he : m (e, e) = e) (h : (x.1 ≤ e.1 ∧ e.1 ≤ y.1) ∨ (y.1 ≤ e.1 ∧ e.1 ≤ x.1)) :
 m (x, y) = ⟨min x.1 y.1, ze x.2.1 y.2.1, qu x.2.2⟩ := by
 obtain⟨f,i⟩:=xO g j he;rcases h with ⟨b,c⟩|⟨a,d⟩
 · have:m (x,y)=x:=by rw[←(f x b).2,g.1,(i y c).1,(f x b).2]
   exact this.trans (qb (qo (b.trans c)).symm)
 · have:m (x,y)=y:=by rw[←(f y a).1,←g.1,(i x d).2,(f y a).1]
   exact this.trans (qb (qh (a.trans d)).symm)
private def xi : zY 0 1 where
  toFun p := ⟨min p.1.1 p.2.1, ze p.1.2.1 p.2.2.1, qu p.1.2.2⟩
  continuous_toFun := qi
    ((qc.comp qD).min
      (qc.comp qz)) _
private def qW : zY 0 1 where
  toFun p := ⟨max p.1.1 p.2.1, z4 p.1.2.1, q4 p.1.2.2 p.2.2.2⟩
  continuous_toFun := qi
    ((qc.comp qD).max
      (qc.comp qz)) _
private noncomputable def ve : zY 0 1 where
  toFun p := ⟨p.1.1 * p.2.1, zk p.1.2.1 p.2.2.1, mul_le_one₀ p.1.2.2 p.2.2.1 p.2.2.2⟩
  continuous_toFun := qi
    ((qc.comp qD).mul
      (qc.comp qz)) _
private noncomputable def vu : zY 0 1 where
  toFun p := ⟨max 0 (p.1.1 + p.2.1 - 1), qp _ _,
    q4 qx (by linarith [p.1.2.2, p.2.2.2])⟩
  continuous_toFun := qi (qe.max
    (((qc.comp qD).add
      (qc.comp qz)).sub qe)) _
private noncomputable def za : zY 0 1 where
  toFun p := ⟨p.1.1 + p.2.1 - p.1.1 * p.2.1,
    by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2],
    by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩
  continuous_toFun := qi
    (((qc.comp qD).add
      (qc.comp qz)).sub
      ((qc.comp qD).mul
        (qc.comp qz))) _
private noncomputable def xv : zY 0 1 where
  toFun p := ⟨min 1 (p.1.1 + p.2.1),
    ze qx (vy p.1.2.1 p.2.2.1), ql _ _⟩
  continuous_toFun := qi (qe.min
    ((qc.comp qD).add
      (qc.comp qz))) _
private noncomputable def qL : qI ≃ₜ qI := xN 0 1
private theorem xl (x : qI) : (qL x : qa) = 1 - x.1 := by
 simp[qL,xN]
private theorem jb : qL.symm = qL := rfl
private theorem xR : qL i0 = i1 := qb (by simp [xl, i0, i1])
private theorem xS : qL i1 = i0 := qb (by simp [xl, i0, i1])
private theorem vE : qk qL ve = za := by
 ext p;simp[qk,jb,xl,ve,za];ring
private theorem vD : qk qL vu = xv := by
 ext p
 change 0+1-max 0 (0+1-p.1.1+(0+1-p.2.1)-1)=min 1 (p.1.1+p.2.1);rcases qv (p.1.1+p.2.1) 1 with h|h
 · rw[qf (by linarith),qh h];ring
 · rw[qm (by linarith),qo h];ring
private theorem kj : qk qL xi = qW := by
 ext p
 change 0+1-min (0+1-p.1.1) (0+1-p.2.1)=max p.1.1 p.2.1;rcases qv p.1.1 p.2.1 with h|h
 · rw[qh (by linarith),qf h];ring
 · rw[qo (by linarith),qm h];ring
private theorem jh : qK ve i1 :=
 ⟨fun x y z=>qb (mul_assoc x.1 y.1 z.1),fun x=>⟨qb (one_mul x.1),qb (mul_one x.1)⟩⟩
private theorem k2 : zD ve :=
 fun x y=>qb (mul_comm x.1 y.1)
private theorem vG : qA ve i0 :=
 fun x=>⟨qb (zero_mul x.1),qb (mul_zero x.1)⟩
private theorem jj : qK vu i1 := by
 refine⟨fun x y z=>qb ?_,fun x=>⟨qb ?_,qb ?_⟩⟩
 · change max 0 (max 0 (x.1+y.1-1)+z.1-1)=max 0 (x.1+max 0 (y.1+z.1-1)-1)
   have b:=x.2.2;have a:=z.2.2;rcases qv 0 (x.1+y.1-1) with h1|h1 <;>
    rcases qv 0 (y.1+z.1-1) with h2|h2
   · rw[qf h1,qf h2,show x.1+y.1-1+z.1-1=x.1+(y.1+z.1-1)-1 by ring]
   · rw[qf h1,qm h2,qm (by linarith),qm (by linarith)]
   · rw[qm h1,qf h2,qm (by linarith),qm (by linarith)]
   · rw[qm h1,qm h2,qm (by linarith),qm (by linarith)]
 · change max 0 (1+x.1-1)=x.1;simp[max_eq_right x.2.1]
 · change max 0 (x.1+1-1)=x.1;simp[max_eq_right x.2.1]
private theorem k1 : zD vu :=
 fun x y=>qb (by change max 0 (x.1+y.1-1)=max 0 (y.1+x.1-1);rw[add_comm])
private theorem vH : qA vu i0 := fun x =>
  ⟨qb (by change max 0 (0 + x.1 - 1) = 0; exact qm (by linarith [x.2.2])),
   qb (by change max 0 (x.1 + 0 - 1) = 0; exact qm (by linarith [x.2.2]))⟩
private theorem jg : qK xi i1 :=
 ⟨fun x y z=>qb (xq x.1 y.1 z.1),fun x=>⟨qb (qh x.2.2),qb (qo x.2.2)⟩⟩
private theorem xF : qA xi i0 :=
 fun x=>⟨qb (qo x.2.1),qb (qh x.2.1)⟩
private theorem xx : qK qW i0 :=
 ⟨fun x y z=>qb (xs x.1 y.1 z.1),fun x=>⟨qb (qf x.2.1),qb (qm x.2.1)⟩⟩
private theorem vJ : zD qW := fun x y => qb (kc x.1 y.1)
private theorem xa : qA qW i1 :=
 fun x=>⟨qb (qm x.2.2),qb (qf x.2.2)⟩
private theorem xn : qK za i0 := by
 rw[←vE,←xS];exact qG qL jh
private theorem j3 : zD za := by
 rw[←vE];exact xj qL k2
private theorem xf : qA za i1 := by
 rw[←vE,←xR];exact zj qL vG
private theorem ji : qK xv i0 := by
 rw[←vD,←xS];exact qG qL jj
private theorem Qg : zD xv := by
 rw[←vD];exact xj qL k1
private theorem v7 : qA xv i1 := by
 rw[←vD,←xR];exact zj qL vH
private def qg (r : qa) : qI :=
 ⟨max 0 (min 1 r),qp _ _,q4 qx (ql _ _)⟩
private theorem qU : Continuous qg :=
 qi (qe.max (qe.min zP)) _
private theorem qr {r : qa} (a : r ∈ qd (0 : qa) 1) : qg r = ⟨r, a⟩ :=
 qb (by simp[qg,min_eq_right a.2,max_eq_right a.1])
private theorem zu (x : qI) : qg x.1 = x := qr x.2
private theorem Ql {a b : qa} {m : zY a b} {u : qd a b} (c : qK m u)
    (x : qd a b) (p : ℕ) : ∀ q, xm m u x (p * q) = xm m u (xm m u x p) q
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, Nat.add_comm, v3 c, Ql c x p q, xm]
private theorem Qm {a b : qa} {m : zY a b} {u : qd a b} (c : qK m u)
 (x : qd a b) : xm m u x 2 = m (x, x) := by
 change m (x,m (x,u))=m (x,x);rw[(c.2 x).2]
private theorem ka {m : zY 0 1} (q : qK m i1) (s : qA m i0)
 (k : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) {x : qI} (t : x.1 < 1) :
 Tendsto (fun n => xm m i1 x n) q6 (nhds i0) := by
 obtain⟨p,_,_⟩:=zU q s;have c:Antitone (fun n=>(xm m i1 x n).1):=antitone_nat_of_succ_le fun n=>by
  simp only[xm];exact(p _ _).trans (qR _ _)
 have b:BddBelow (Set.range fun n=>(xm m i1 x n).1):=⟨0,by rintro _ ⟨n,rfl⟩;exact(xm m i1 x n).2.1⟩
 have d:(⨅ n,(xm m i1 x n).1)≤x.1:=(ciInf_le b 1).trans (by rw[jN q])
 let l:qI:=⟨⨅ n,(xm m i1 x n).1,le_ciInf fun n=>(xm m i1 x n).2.1,d.trans x.2.2⟩
 have a:Tendsto (fun n=>xm m i1 x n) q6 (nhds l):=x1.mpr (tendsto_atTop_ciInf c b)
 have i:m (l,l)=l:=xk (m.continuous.continuousAt.tendsto.comp (a.prodMk_nhds a)) (by
  refine(a.comp (Filter.tendsto_atTop_mono (f:=id) (g:=fun n=>2*n) (fun n=>by dsimp;omega)
    Filter.tendsto_id)).congr fun n=> ?_
  dsimp;rw[Nat.two_mul,←v3 q])
 have r:l=i0:=by
  by_contra o
  have j:0<l.1:=qy l.2.1 fun h=>o (qb h.symm);exact k l j (d.trans_lt t) i
 exact r▸a
private theorem kZ {m : zY 0 1} (b : qK m i1) (k : qA m i0)
 (y : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) {x y₁ y₂ : qI}
 (B : y₁.1 < y₂.1) (j : 0 < (m (x, y₂)).1) : (m (x, y₁)).1 < (m (x, y₂)).1 := by
  have A:=(zU b k).2.1 x y₁ y₂ B.le;refine qy A fun o=> ?_
  have i:m (x,y₁)=m (x,y₂):=qb o
  have s:zd (fun t:qa=>(m (y₂,qg t):qa)) (qd 0 1):=(qc.comp (m.continuous.comp
      (qe.prodMk qU))).continuousOn
  obtain⟨c,d,l⟩:=zw qx s
    ⟨by change (m (y₂,qg 0)).1≤y₁.1;rw[qr ⟨qE 0,qx⟩];exact((qq qn (k y₂).2).trans_le y₁.2.1),
     by rw[qr ⟨qx,qE (1:qa)⟩];change y₁.1≤(m (y₂,i1)).1;rw[(b.2 y₂).2];exact B.le⟩
  have g:m (y₂,⟨c,d⟩)=y₁:=qb (by simpa[qr d] using l);have h:c<1:=qy d.2 fun r=>by
    have u:(⟨c,d⟩:qI)=i1:=qb r;rw[u,(b.2 y₂).2] at g;exact B.ne (qq qn g.symm)
  let w:=m (x,y₂)
  have p:m (w,⟨c,d⟩)=w:=by dsimp[w];rw[b.1,g,i]
  have v : ∀n,m (w,xm m i1 ⟨c,d⟩ n)=w:=fun n=>by
    induction n with
    | zero=>exact(b.2 w).2
    | succ n ih=>rw[xm,←b.1,p,ih]
  have a:(⟨c,d⟩:qI).1<1:=h
  have q:w=m (w,i0):=xk ((z3 (x:=w) (f:=q6)).congr fun n=>(v n).symm)
    (m.continuous.continuousAt.tendsto.comp (z3.prodMk_nhds (ka b k y a)))
  exact j.ne' (qq qn (q.trans (k w).2))
private theorem ki {m : zY 0 1} (k : qK m i1) (n : qA m i0)
 (f : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) {y : qI} (c : 0 < y.1) (d : y.1 < 1) :
 ∃ r : qI, y.1 < r.1 ∧ r.1 < 1 ∧ m (r, r) = y := by
 have j:zd (fun t:qa=>(m (qg t,qg t):qa)) (qd 0 1):=(qc.comp (m.continuous.comp
  (qU.prodMk qU))).continuousOn
 obtain⟨t,o,l⟩:=zw qx j
  ⟨by change (m (qg 0,qg 0)).1≤y.1;rw[qr ⟨qE 0,qx⟩];exact((qq qn (n i0).1).trans_le c.le),
      by rw[qr ⟨qx,qE (1:qa)⟩];change y.1≤(m (i1,i1)).1;rw[(k.2 i1).1];exact d.le⟩
 let r:qI:=⟨t,o⟩;have a:m (r,r)=y:=qb (by simpa[r,qr o] using l)
 have i:y.1 ≤ r.1:=a▸((zU k n).1 r r).trans (ql _ _);have b:r.1<1:=qy r.2.2 fun h1=>by
  have:r=i1:=qb h1;rw[this,(k.2 i1).1] at a;exact d.ne (qq qn a.symm)
 have g:y.1 < r.1:=qy i fun h=> f r (h▸c) b (a.trans (qb h));exact⟨r,g,b,a⟩
private noncomputable def vf {m : zY 0 1} (i : qK m i1) (g : qA m i0)
    (b : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) (c : qI)
    (f : 0 < c.1) (d : c.1 < 1) : ℕ → { r : qI // 0 < r.1 ∧ r.1 < 1 }
  | 0 => ⟨c, f, d⟩
  | n + 1 =>
    let a := vf i g b c f d n
    let h := ki i g b a.2.1 a.2.2
    ⟨kd h, a.2.1.trans (vd h).1,
     (vd h).2.1⟩
private theorem kB {m : zY 0 1} (g : qK m i1) (f : qA m i0)
 (a : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) (c : qI) (d : 0 < c.1) (b : c.1 < 1) (n : ℕ) :
 m ((vf g f a c d b (n + 1)).1, (vf g f a c d b (n + 1)).1) = (vf g f a c d b n).1 :=
 (vd (ki g f a (vf g f a c d b n).2.1 (vf g f a c d b n).2.2)).2.2
private theorem Qi {m : zY 0 1} (g : qK m i1) (f : qA m i0)
 (a : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) (c : qI) (d : 0 < c.1) (b : c.1 < 1) (n : ℕ) :
 ((vf g f a c d b n).1 : qa) < ((vf g f a c d b (n + 1)).1 : qa) :=
 (vd (ki g f a (vf g f a c d b n).2.1 (vf g f a c d b n).2.2)).1
private theorem kX {m : zY 0 1} (q : qK m i1) (p : qA m i0)
 (b : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) (c : qI) (a : 0 < c.1) (d : c.1 < 1) :
 Tendsto (fun n => (vf q p b c a d n).1) q6 (nhds i1) := by
 let r (n : ℕ):qI:=(vf q p b c a d n).1
 have i:Monotone (fun n=>(r n).1):=monotone_nat_of_le_succ fun n=>(Qi q p b c a d n).le
 have f:BddAbove (Set.range fun n=>(r n).1):=⟨1,by rintro _ ⟨n,rfl⟩;exact(r n).2.2⟩
 have o:c.1 ≤ ⨆ n,(r n).1:=le_ciSup f 0
 let l:qI:=⟨⨆ n,(r n).1,a.le.trans o,ciSup_le fun n=>(r n).2.2⟩
 have j:Tendsto r q6 (nhds l):=x1.mpr (tendsto_atTop_ciSup i f)
 have g:Tendsto (fun n=>r (n+1)) q6 (nhds l):=(xD 1).mpr j
 have k:m (l,l)=l:=xk (m.continuous.continuousAt.tendsto.comp (g.prodMk_nhds g))
  (j.congr fun n=>(kB q p b c a d n).symm)
 have s:l=i1:=by
  by_contra t
  exact b l (a.trans_le o) (qy l.2.2 fun h=>t (qb h)) k
 exact s▸j
private theorem k8 {m : zY 0 1} (E : qK m i1) (hz : qA m i0)
 (L : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) (c : qI) (Z : 0 < c.1) (V : c.1 < 1) :
 ∃ o : qa → qI, zd o (Ici 0) ∧ o 0 = i1 ∧ o 1 = c ∧
 (∀ s t, 0 ≤ s → 0 ≤ t → o (s + t) = m (o s, o t)) ∧
 (∀ s t, 0 ≤ s → s < t → 0 < (o s).1 → (o t).1 < (o s).1) ∧ Tendsto o q6 (nhds i0) ∧
 (∀ n k : ℕ, o ((k : qa) / (2 : qa) ^ n) = xm m i1 (vf E hz L c Z V n).1 k) := by
  let r (n : ℕ):qI:=(vf E hz L c Z V n).1;let d (n k : ℕ):qI:=xm m i1 (r n) k
  have l : ∀n j k,d (n+j) (2^j*k)=d n k:=by
    intro n j
    induction j with
    | zero=>intro k;simp[d]
    | succ j ih=>
      intro k;have aQ:xm m i1 (r (n+j+1)) 2=r (n+j):=(Qm E _).trans (kB E hz L c Z V (n+j))
      change xm m i1 (r (n+j+1)) (2^(j+1)*k)=d n k;rw[Nat.pow_succ',Nat.mul_assoc,Ql E,aQ]
      exact ih k
  have J : ∀n w F,w<F →
      (d n F).1≤(d n w).1∧(0<(d n w).1→(d n F).1<(d n w).1):=by
    intro n w F A;obtain⟨p,rfl⟩ : ∃p,F=w+(p+1):=⟨F-w-1,by omega⟩
    have ar:d n (w+(p+1))=m (d n w,d n (p+1)):=v3 E (r n) w (p+1);have ax:(d n (p+1)).1<1:=by
      have X:(d n (p+1)).1≤(r n).1:=by
        dsimp[d];rw[Nat.add_comm p 1,v3 E,jN E];exact((zU E hz).1 _ _).trans (ql _ _)
      exact X.trans_lt (vf E hz L c Z V n).2.2
    rw[ar];refine⟨((zU E hz).1 _ _).trans (ql _ _),fun a3=> ?_⟩
    have h:=kZ E hz L (x:=d n w) (y₁:=d n (p+1)) (y₂:=i1) ax (by rwa[(E.2 _).2]);rwa[(E.2 _).2] at h
  have H : ∀(b i a g : ℕ),(i:qa)/2^b≤(g:qa)/2^a →
      (d a g).1≤(d b i).1:=by
    intro b i a g K
    have X:(2:qa)^b>0:=by positivity
    have h2:(2:qa)^a>0:=by positivity
    rw[div_le_div_iff₀ X h2] at K
    have ab:i*2^a ≤ g*2^b:=by exact_mod_cast K
    have a9:d b i=d (b+a) (2^a*i):=(l b a i).symm;have aj:d a g=d (b+a) (2^b*g):=by
      rw[Nat.add_comm];exact(l a b g).symm
    rw[a9,aj];rcases q3 (by linarith:2^a*i≤2^b*g) with ae|A
    · rw[ae]
    · exact(J _ _ _ A).1
  have P : ∀(b i a g : ℕ),(i:qa)/2^b<(g:qa)/2^a →
      0<(d b i).1→(d a g).1<(d b i).1:=by
    intro b i a g A a3
    have X:(2:qa)^b>0:=by positivity
    have h2:(2:qa)^a>0:=by positivity
    rw[div_lt_div_iff₀ X h2] at A;have ab:2^a*i<2^b*g:=by
      have:i*2^a < g*2^b:=by exact_mod_cast A
      linarith
    have a9:d b i=d (b+a) (2^a*i):=(l b a i).symm;have aj:d a g=d (b+a) (2^b*g):=by
      rw[Nat.add_comm];exact(l a b g).symm
    rw[a9,aj];exact(J _ _ _ ab).2 (a9▸a3)
  have aL : ∀(b i a g : ℕ),(i:qa)/2^b=(g:qa)/2^a→d b i=d a g:=
    fun b i a g h=>qb (qZ (H _ _ _ _ h.ge) (H _ _ _ _ h.le))
  have aF : ∀b i a g,m (d b i,d a g) =
      d (b+a) (2^a*i+2^b*g):=fun b i a g=>by
    rw[←l b a i,show d a g=d (b+a) (2^b*g) by
      rw[Nat.add_comm];exact(l a b g).symm,←v3 E]
  let S (t:qa):Set qa:={v | ∃n k : ℕ,t<(k:qa)/2^n∧v=(d n k).1}
  have G : ∀t:qa,(S t).Nonempty:=fun t=>by
    obtain⟨k,hk⟩:=exists_nat_gt t;exact⟨(d 0 k).1,0,k,by simpa using hk,rfl⟩
  have O : ∀t:qa,BddAbove (S t):=fun _=> ⟨1,by rintro _ ⟨n,k,_,rfl⟩;exact(d n k).2.2⟩
  let o (t:qa):qI:=if t≤0 then i1
    else ⟨sSup (S t),(vd (G t)).elim fun n hn=>hn.elim fun k hk=>
        (hk.2▸(d n k).2.1).trans (kG (O t) ⟨n,k,hk⟩),
      csSup_le (G t) (by rintro _ ⟨n,k,_,rfl⟩;exact(d n k).2.2)⟩
  have D : ∀t:qa,∀n k : ℕ,t<(k:qa)/2^n→(d n k).1≤(o t).1:=by
    intro t n k A;dsimp only[o];split_ifs with M
    · exact(d n k).2.2
    · exact kG (O t) ⟨n,k,A,rfl⟩
  have C : ∀t:qa,∀n k : ℕ,(k:qa)/2^n≤t→(o t).1≤(d n k).1:=by
    intro t n k K;dsimp only[o];split_ifs with M
    · have ai:k=0:=by
        have X:(k:qa)≤0:=by
          have hp:(0:qa)<2^n:=by positivity
          have:=(div_le_iff₀ hp).mp (K.trans M);linarith
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast X)
      simp[ai,d,xm,i1]
    · exact csSup_le (G t) (by rintro _ ⟨n',k',A,rfl⟩;exact H _ _ _ _ (K.trans A.le))
  have I:Tendsto r q6 (nhds i1):=kX E hz L c Z V;have u : ∀n k : ℕ,o ((k:qa)/2^n)=d n k:=fun n k=>by
    apply qb;apply qZ (C _ n k (qE _))
    have ay : ∀j : ℕ,(m (d n k,r (n+j))).1≤(o ((k:qa)/2^n)).1:=fun j=>by
      have A:(k:qa)/2^n<((2^j*k+1 : ℕ):qa)/2^(n+j):=by
        have X:(0:qa)<2^n:=by positivity
        have h2:(0:qa)<2^(n+j):=by positivity
        rw[div_lt_div_iff₀ X h2,pow_add];push_cast;linarith [X]
      have ae:m (d n k,r (n+j))=d (n+j) (2^j*k+1):=by
        rw[←l n j k,←jN E (r (n+j)),←v3 E]
      rw[ae];exact D _ (n+j) (2^j*k+1) A
    have ac:Tendsto (fun j=>r (n+j)) q6 (nhds i1):=
      ((xD (f:=r) n).mpr I).congr fun j=>by rw[Nat.add_comm]
    have a2:Tendsto (fun j=>(m (d n k,r (n+j))).1) q6 (nhds (m (d n k,i1)).1):=
      (qc.comp m.continuous).continuousAt.tendsto.comp (z3.prodMk_nhds ac)
    rw[(E.2 (d n k)).2] at a2;exact le_of_tendsto' a2 ay
  have al : ∀s t,s≤t→(o t).1≤(o s).1:=fun s t ah=>by
    dsimp only[o];split_ifs with M hs
    · exact qE _
    · linarith
    · exact csSup_le (G t) (by rintro _ ⟨n,k,_,rfl⟩;exact(d n k).2.2)
    · exact csSup_le_csSup (O s) (G t) (by rintro _ ⟨n,k,A,rfl⟩;exact⟨n,k,ah.trans_lt A,rfl⟩)
  have a5 : ∀t:qa,0<t →
      ∀ε>0,∃n k : ℕ,(k:qa)/2^n<t∧(d n k).1<(o t).1+ε:=by
    intro t M ε Q;by_contra aa
    let R:=(o t).1+ε;have hR : ∀n k : ℕ,(k:qa)/2^n<t→min 1 R≤(d n k).1:=fun n k A=>by
      refine qX (q9 fun h=>aa ⟨n,k,A,h⟩)
    let y:qI:=⟨min 1 R,ze qx (by linarith [(o t).2.1]),ql _ _⟩;have ag:(o t).1<y.1:=by
      have aq:(o t).1<1:=by
        by_contra X
        have aS:(o t).1=1:=qZ (o t).2.2 (q9 X)
        exact aa ⟨0,0,by simpa using M,by linarith [(d 0 0).2.2]⟩
      exact vA aq (by linarith)
    have T : ∀j : ℕ,t>1/(2:qa)^(j+1) →
        (m (y,r j)).1≤(o t).1:=fun j aI=>by
      let n:=j+1;let k:=Nat.floor (t*(2:qa)^n)
      have a8:(0:qa)<2^n:=by positivity
      have aK:1≤k:=Nat.one_le_iff_ne_zero.mpr fun ai=>by
        have:t*2^n<1:=(Nat.floor_eq_zero.mp ai);have:=(div_lt_iff₀ a8).mp aI;linarith
      have aw:((k-1 : ℕ):qa)/2^n<t:=by
        rw[div_lt_iff₀ a8,Nat.cast_sub aK];have aM:(k:qa)≤t*2^n:=Nat.floor_le (zk M.le a8.le)
        norm_num;linarith
      have az:t<((k+1 : ℕ):qa)/2^n:=by
        rw[lt_div_iff₀ a8];push_cast;exact Nat.lt_floor_add_one _
      have ad:y.1≤(d n (k-1)).1:=hR n (k-1) aw
      have h2:d n 2=r j:=(Qm E (r (j+1))).trans (kB E hz L c Z V j)
      have af:m (d n (k-1),r j)=d n (k+1):=by
        rw[←h2,←v3 E];congr 1;omega
      calc (m (y,r j)).1≤(m (d n (k-1),r j)).1:=
            (zU E hz).2.2 _ _ _ ad
        _=(d n (k+1)).1:=by rw[af]
        _≤(o t).1:=D t n (k+1) az
    have ak : ∀ᶠ j : ℕ in q6,(m (y,r j)).1≤(o t).1:=by
      have h0:Tendsto (fun j : ℕ =>(1:qa)/2^(j+1)) q6 (nhds 0):=by
        simp_rw [one_div,←inv_pow]
        exact(xD 1).mpr (xz (by norm_num) (by norm_num))
      exact(h0.eventually (je M)).mono fun j hj=>T j hj
    have av:Tendsto (fun j=>(m (y,r j)).1) q6 (nhds y.1):=by
      have:=(qc.comp m.continuous).continuousAt.tendsto.comp ((z3 (x:=y)).prodMk_nhds I)
      simpa[Function.comp_def,(E.2 y).2] using this
    exact ag.not_ge (le_of_tendsto av ak)
  have B:zd o (Ici 0):=by
    intro t M;rw[ContinuousWithinAt,x1,vB];intro ε Q;by_cases ao:t=0
    · subst ao
      have ak:=(x1.mp I).eventually (Metric.ball_mem_nhds (1:qa) Q);obtain⟨n,hn⟩:=ak.exists
      refine⟨1/(2:qa)^n,by positivity,fun s hs U=> ?_⟩
      have aG:0≤s:=hs;have A:s<(1:qa)/2^n:=by
        simpa[Real.dist_eq,abs_of_nonneg aG] using U
      have aU:(r n).1≤(o s).1:=by
        have:=D s n 1 (by simpa using A);simpa[d,jN E] using this
      have h0:(o 0).1=1:=by simp[o,i1]
      rw[h0,vj,j7 (by linarith [(o s).2.2])];have aW:1-(r n).1 < ε:=by
        change dist (r n).1 (1:qa) < ε at hn;rw[vj] at hn
        rwa[j7 (by linarith [(r n).2.2]),neg_sub] at hn
      linarith
    · have aB:0<t:=qy M (Ne.symm ao)
      obtain⟨b,i,aD,aE⟩:=a5 t aB ε Q
      obtain⟨a,g,Y,aC⟩ : ∃a g : ℕ,t<(g:qa)/2^a ∧
          (o t).1-ε<(d a g).1:=by
        have a0:(o t).1-ε<sSup (S t):=by
          have:(o t).1=sSup (S t):=by simp[o,not_le.mpr aB]
          linarith
        obtain⟨_,⟨a,g,Y,rfl⟩,au⟩:=exists_lt_of_lt_csSup (G t) a0;exact⟨a,g,Y,au⟩
      let δ:=min (t-(i:qa)/2^b) ((g:qa)/2^a-t)
      refine⟨δ,vA (by linarith) (by linarith),fun s _ U=> ?_⟩
      rw[vj,jr] at U ⊢
      have aP:(i:qa)/2^b≤s:=by linarith [ql (t-(i:qa)/2^b) ((g:qa)/2^a-t)]
      have aO:s<(g:qa)/2^a:=by linarith [qR (t-(i:qa)/2^b) ((g:qa)/2^a-t)]
      have aw:=D s a g aO;have az:=C s b i aP;constructor<;>linarith
  have q : ∀s:qa,0≤s →Tendsto (fun n : ℕ =>((Nat.floor (s*2^n) : ℕ):qa)/2^n)
        q6 (nhds s):=fun s hs=>by
    rw[Metric.tendsto_atTop];intro ε Q;have h0:Tendsto (fun n : ℕ =>(1:qa)/2^n) q6 (nhds 0):=by
      simp_rw [one_div,←inv_pow]
      exact xz (by norm_num) (by norm_num)
    obtain⟨N,hN⟩:=(Metric.tendsto_atTop.mp h0) ε Q;refine⟨N,fun n hn=> ?_⟩
    have hp:(0:qa)<2^n:=by positivity
    have K:((Nat.floor (s*2^n) : ℕ):qa)/2^n≤s:=(div_le_iff₀ hp).mpr (Nat.floor_le (zk hs hp.le))
    have au:s-1/2^n<((Nat.floor (s*2^n) : ℕ):qa)/2^n:=by
      rw[sub_div' hp.ne',div_lt_div_iff_of_pos_right hp];linarith [Nat.lt_floor_add_one (s*2^n)]
    have aJ:=hN n hn;rw[vj,sub_zero,jl (by positivity)] at aJ;rw[vj,jr];constructor<;>linarith
  have a1 : ∀s t,0≤s→0≤t → o (s+t)=m (o s,o t):=fun s t hs M=>by
    let qs (n : ℕ):=((Nat.floor (s*2^n) : ℕ):qa)/2^n
    let qt (n : ℕ):=((Nat.floor (t*2^n) : ℕ):qa)/2^n
    have aN:Tendsto qs q6 (nhdsWithin s (Ici 0)):=xp _ (q s hs)
        (xt fun n=>qV (Nat.cast_nonneg _) (pow_nonneg (by norm_num:(0:qa)≤2) n))
    have aH:Tendsto qt q6 (nhdsWithin t (Ici 0)):=xp _ (q t M)
        (xt fun n=>qV (Nat.cast_nonneg _) (pow_nonneg (by norm_num:(0:qa)≤2) n))
    have an:Tendsto (fun n=>qs n+qt n) q6 (nhdsWithin (s+t) (Ici 0)):=xp _ ((q s hs).add (q t M))
        (xt fun n=>vy (qV (Nat.cast_nonneg _) (pow_nonneg
          (by norm_num:(0:qa)≤2) n)) (qV (Nat.cast_nonneg _) (pow_nonneg (by norm_num:(0:qa)≤2) n)))
    have T : ∀n,o (qs n+qt n)=m (o (qs n),o (qt n)):=fun n=>by
      let ks:=Nat.floor (s*2^n);let kt:=Nat.floor (t*2^n);have aA:qs n+qt n=((ks+kt : ℕ):qa)/2^n:=by
        dsimp[qs,qt,ks,kt];rw[←add_div,Nat.cast_add]
      rw[aA,u n (ks+kt),u n ks,u n kt];exact v3 E (r n) ks kt
    exact xk ((B (s+t) (vy hs M)).tendsto.comp an) ((m.continuous.continuousAt.tendsto.comp
        (((B s hs).tendsto.comp aN).prodMk_nhds ((B t M).tendsto.comp aH))).congr
          fun n=>(T n).symm)
  have W : ∀s t,0≤s → s<t→0<(o s).1→(o t).1<(o s).1:=by
    intro s t _ ah a3;have h0:Tendsto (fun n : ℕ =>(1:qa)/2^n) q6 (nhds 0):=by
      simp_rw [one_div,←inv_pow]
      exact xz (by norm_num) (by norm_num)
    obtain⟨n,hn⟩:=(h0.eventually (je (k0 (zH.mpr ah) (by norm_num:(0:qa)<3)))).exists
    have hp:(0:qa)<2^n:=by positivity
    let k:=Nat.floor (s*2^n)+1;have X:s<(k:qa)/2^n:=by
      rw[lt_div_iff₀ hp];dsimp[k];push_cast;exact Nat.lt_floor_add_one _
    have h2:((k+1 : ℕ):qa)/2^n≤t:=by
      have aR:(k:qa)/2^n≤s+1/2^n:=by
        have aM:((Nat.floor (s*2^n) : ℕ):qa)/2^n≤s:=
          (div_le_iff₀ hp).mpr (Nat.floor_le (zk ‹0≤s› hp.le))
        dsimp[k];push_cast;rw[add_div];linarith
      have aV:((k+1 : ℕ):qa)/2^n=(k:qa)/2^n+1/2^n:=by
        rw[←add_div];push_cast;rfl
      linarith
    have a6:(k:qa)/2^n<((k+1 : ℕ):qa)/2^n:=vz (by exact_mod_cast jW k) hp
    rcases q3 (d n k).2.1 with aT|ap
    · linarith [C t n k (a6.le.trans h2),(o t).2.1]
    · exact(C t n (k+1) h2).trans_lt ((P n k n (k+1) a6 ap).trans_le (D s n k X))
  have a4:Tendsto o q6 (nhds i0):=by
    rw[x1,Metric.tendsto_atTop];intro ε Q;have a7:=x1.mp (ka E hz L V)
    obtain⟨N,hN⟩:=(Metric.tendsto_atTop.mp a7) ε Q;refine⟨(N:qa),fun t M=> ?_⟩
    have K:(o t).1≤(d 0 N).1:=C t 0 N (by simpa using M);have am:=hN N (qE N)
    simp only[i0,Real.dist_eq,sub_zero,abs_of_nonneg (o t).2.1,zi (xm m i1 c N).2.1] at am ⊢
    exact K.trans_lt am
  refine⟨o,B,by simp[o,i1],?_,a1,W,a4,u⟩
  simpa[d,r,vf,jN E] using u 0 1
private noncomputable def v6 (f : qI → qI) (d : Continuous f)
    (c : zV fun x : qI => (f x : qa)) (l : f i0 = i0) (k : f i1 = i1) :
    qI ≃ₜ qI :=
  OrderIso.toHomeomorph
    { toFun := f
      invFun := fun y =>
        let h : ∃ x : qI, f x = y := by
          have g : zd (fun t : qa => (f (qg t) : qa)) (qd 0 1) :=
            (qc.comp (d.comp qU)).continuousOn
          obtain ⟨t, j, i⟩ := zw qx g
            ⟨by change (f (qg 0)).1 ≤ y.1; rw [qr ⟨qE 0, qx⟩]; exact ((qq qn l).trans_le y.2.1),
             by rw [qr ⟨qx, qE (1 : qa)⟩]; change y.1 ≤ (f i1).1; rw [k]; exact y.2.2⟩
          exact ⟨⟨t, j⟩, qb (by simpa [qr j] using i)⟩
        kd h
      left_inv := fun x => by
        apply c.injective
        exact qq qn (vd (_ : ∃ z : qI, f z = f x))
      right_inv := fun y => vd (_ : ∃ z : qI, f z = y)
      map_rel_iff' := fun {a b} => c.le_iff_le }
private theorem kz {m : zY 0 1} (hm : qK m i1) (hz : qA m i0)
 (ak : ∀ x : qI, 0 < x.1 → x.1 < 1 → m (x, x) ≠ x) : ((∀ x : qI, 0 < x.1 → 0 < (m (x, x)).1) ∧
 ∃ φ : qI ≃ₜ qI, zV (fun x : qI => (φ x : qa)) ∧ φ i0 = i0 ∧ φ i1 = i1 ∧ qk φ ve = m) ∨
 ((∃ x : qI, 0 < x.1 ∧ m (x, x) = i0) ∧ ∃ φ : qI ≃ₜ qI, zV (fun x : qI => (φ x : qa)) ∧
 φ i0 = i0 ∧ φ i1 = i1 ∧ qk φ vu = m) := by
  by_cases V : ∃x:qI,0<x.1∧m (x,x)=i0
  · right;refine⟨V,?_⟩
    obtain⟨s,X,E⟩:=V;let Z:Set qa:={t∈qd (0:qa) 1|(m (qg t,qg t):qa)=0}
    have ae:zI Z:=isClosed_Icc.inter (jn (qc.comp (m.continuous.comp (qU.prodMk qU))) qe)
    have aj:Z.Nonempty:=⟨s.1,s.2,by simpa[zu s,i0] using qq qn E⟩
    have C:BddAbove Z:=⟨1,fun _ h=>h.1.2⟩;have a7:sSup Z∈Z:=ae.csSup_mem aj C
    let c:qI:=⟨sSup Z,a7.1⟩;have a6:m (c,c)=i0:=qb (by have h2:=a7.2;rwa[qr a7.1] at h2)
    have ah:0<c.1:=lt_of_lt_of_le X (kG C ⟨s.2,by simpa[zu s,i0] using qq qn E⟩)
    have ax:c.1<1:=qy c.2.2 fun h1=>by
      have:c=i1:=qb h1;rw[this,(hm.2 i1).1] at a6;exact one_ne_zero (qq qn a6)
    obtain⟨g,Q,T,U,a,b,_,r⟩:=k8 hm hz ak c ah ax;have L:g 2=i0:=by
      have:(2:qa)=1+1:=by norm_num
      rw[this,a 1 1 qx qx,U,a6]
    have J : ∀t:qa,2≤t→g t=i0:=fun t ht=>by
      obtain⟨u,rfl⟩ : ∃u,t=2+u:=⟨t-2,by ring⟩;rw[a 2 u (by norm_num) (by linarith),L,(hz _).1]
    have d : ∀t:qa,0≤t→t<2→0<(g t).1:=fun t ad aD=>by
      have h0:Tendsto (fun n : ℕ =>(1:qa)/2^n) q6 (nhds 0):=by
        simp_rw [one_div,←inv_pow]
        exact xz (by norm_num) (by norm_num)
      obtain⟨n,hn⟩:=(h0.eventually (je (zH.mpr aD))).exists
      have hp:(0:qa)<2^n:=by positivity
      let j:=2^(n+1)-1;have ap:t≤(j:qa)/2^n:=by
        have h1:1≤2^(n+1):=Nat.one_le_pow _ _ (by norm_num)
        rw[le_div_iff₀ hp];dsimp[j];rw[Nat.cast_sub h1];push_cast;rw[pow_succ]
        have:=(div_lt_iff₀ hp).mp hn;linarith
      have D:0<(g ((j:qa)/2^n)).1:=by
        by_contra ay
        have aF:g ((j:qa)/2^n)=i0:=qb (qZ (q9 ay) (g _).2.1);have q:(j:qa)/2^(n+1)<1:=by
          have ao:(0:qa)<2^(n+1):=by positivity
          rw[k4 ao];exact_mod_cast Nat.sub_lt (Nat.one_le_pow _ _ (by norm_num)) vt
        let w:=g ((j:qa)/2^(n+1));have aA:m (w,w)=i0:=by
          dsimp[w];rw[←a _ _ (by positivity) (by positivity)]
          have:(j:qa)/2^(n+1)+(j:qa)/2^(n+1)=(j:qa)/2^n:=by
            rw[pow_succ];ring
          rwa[this]
        have av:w.1≤c.1:=kG C ⟨w.2,by simpa[zu w,i0] using qq qn aA⟩;have aq:c.1<w.1:=by
          have aC:0<w.1:=qy w.2.1 fun h0=>by
            have o:=a ((j:qa)/2^(n+1)) (1-(j:qa)/2^(n+1))
              (qV (Nat.cast_nonneg _) (pow_nonneg (by norm_num:(0:qa)≤2) (n+1)))
              (zo.mpr q.le)
            have aw:w=i0:=qb h0.symm;rw[xK,U] at o
            have an:m (w,g (1-(j:qa)/2^(n+1)))=i0:=by rw[aw,(hz _).1]
            exact ah.ne' (qq qn (o.trans an))
          rw[←U];exact b _ 1 (qV (Nat.cast_nonneg _) (pow_nonneg (by norm_num:(0:qa)≤2) (n+1))) q aC
        exact av.not_gt aq
      have a5:(g ((j:qa)/2^n)).1≤(g t).1:=by
        rcases q3 ap with rfl|N
        · exact qE _
        · by_contra a3
          have ab:0<(g t).1:=qy (g t).2.1 fun h0=>by
            have o:=a t ((j:qa)/2^n-t) ad (zo.mpr N.le);have A:g t=i0:=qb h0.symm
            rw[xK,A,(hz _).1] at o;exact D.ne' (qq qn o)
          linarith [b t _ ad N ab]
      exact D.trans_le a5
    let f (u:qI):qI:=g (2*(1-u.1))
    have a4:Continuous f:=Q.comp_continuous (qe.mul (qe.sub qc))
      (fun u=>zk (by norm_num) (zo.mpr u.2.2))
    have I:zV (fun u:qI=>(f u:qa)):=fun l i h=>by
      have G:l.1 < i.1:=h
      exact b (2*(1-i.1)) (2*(1-l.1)) (zk (by norm_num) (zo.mpr i.2.2)) (by linarith)
        (d _ (zk (by norm_num) (zo.mpr i.2.2)) (by linarith [l.2.1]))
    have B:f i0=i0:=by dsimp[f,i0];norm_num;exact L
    have S:f i1=i1:=by dsimp[f,i1];norm_num;exact T
    let φ:=v6 f a4 I B S;have K : ∀u,φ u=f u:=fun _=>rfl;refine⟨φ,I,B,S,?_⟩
    ext⟨x,y⟩
    obtain⟨u,rfl⟩ : ∃u,φ u=x:=⟨φ.symm x,φ.apply_symm_apply x⟩
    obtain⟨v,rfl⟩ : ∃v,φ v=y:=⟨φ.symm y,φ.apply_symm_apply y⟩
    have O:(qk φ vu) (φ u,φ v)=f (vu (u,v)):=by
      change φ (vu (φ.symm (φ u),φ.symm (φ v)))=f (vu (u,v))
      rw[φ.symm_apply_apply,φ.symm_apply_apply];rfl
    rw[O,K,K];dsimp only[f,vu,ContinuousMap.coe_mk]
    rw[←a _ _ (zk (by norm_num) (zo.mpr u.2.2))
      (zk (by norm_num) (zo.mpr v.2.2))]
    rcases qv 0 (u.1+v.1-1) with h|h
    · rw[qf h];congr 2;ring
    · rw[qm h,show (2:qa)*(1-0)=2 by norm_num,L,
        J _ (by linarith)]
  · left
    have a1 : ∀x:qI,0<x.1→0<(m (x,x)).1:=fun x hx=> qy (m (x,x)).2.1 fun h0=>V ⟨x,hx,qb h0.symm⟩
    refine⟨a1,?_⟩
    have F : ∀x y:qI,0<x.1→0<y.1→0<(m (x,y)).1:=fun x y hx hy=>by
      let z:qI:=⟨min x.1 y.1,ze hx.le hy.le,qu x.2.2⟩;obtain⟨_,aB,aE⟩:=zU hm hz
      exact(a1 z (vA hx hy)).trans_le ((aE z x z (ql _ _)).trans (aB x z y (qR _ _)))
    let c:qI:=⟨1/2,by norm_num,by norm_num⟩
    obtain⟨g,Q,T,_,a,b,a0,r⟩:=k8 hm hz ak c (by dsimp[c];norm_num) (by dsimp[c];norm_num)
    have p : ∀k : ℕ,0<(xm m i1 c k).1:=fun k=>by
      induction k with
      | zero=>simp[xm,i1]
      | succ k ih=>exact F c _ (by dsimp[c];norm_num) ih
    have d : ∀t:qa,0≤t→0<(g t).1:=fun t ht=>by
      obtain⟨k,hk⟩:=exists_nat_ge t;have h1:g (k:qa)=xm m i1 c k:=by
        simpa[vf] using r 0 k
      have a5:(g (k:qa)).1≤(g t).1:=by
        rcases q3 hk with rfl|N
        · exact qE _
        · by_contra a3
          have ab:0<(g t).1:=qy (g t).2.1 fun h0=>by
            have o:=a t ((k:qa)-t) ht (zo.mpr N.le);have A:g t=i0:=qb h0.symm;rw[xK,A,(hz _).1] at o
            exact(h1.symm▸p k).ne' (qq qn o)
          linarith [b t k ht N ab]
      exact(h1▸p k).trans_le a5
    let f (u:qI):qI:=if u.1=0 then i0 else g (-Real.log u.1);have a4:Continuous f:=by
      rw[zF];intro u;by_cases G:u.1=0
      · have a8:u=i0:=qb G
        rw[ContinuousAt,a8,show f i0=i0 by simp[f,i0]];rw[q7];intro ε ai
        obtain⟨M,hM⟩:=(Metric.tendsto_atTop.mp a0) ε ai;let δ:=min (1/2) (Real.exp (-max M 1))
        refine vc.mpr ⟨δ,vA (by norm_num) (v9 _),
          fun v H=> ?_⟩
        by_cases R:v.1=0
        · simp only[f,R,↓reduceIte,dist_self];exact ai
        · have Y:0<v.1:=qy v.2.1 (Ne.symm R)
          have ag:v.1<Real.exp (-max M 1):=by
            have:dist v i0=v.1:=by
              change dist v.1 (0:qa)=v.1;rw[vj,sub_zero,jl Y]
            exact(this▸H).trans_le (qR _ _)
          have af:M ≤ -Real.log v.1:=by
            have:=(Real.log_lt_iff_lt_exp Y).mpr ag;linarith [qp M 1]
          simp only[f,R,↓reduceIte];exact hM (-Real.log v.1) af
      · have W:0<u.1:=qy u.2.1 (Ne.symm G)
        have hg:ContinuousAt (fun v:qI=> -Real.log v.1) u:=
          ((continuousAt_log G).comp qc.continuousAt).neg
        have a3:Tendsto (fun v:qI=> -Real.log v.1) (nhds u) (nhdsWithin (-Real.log u.1) (Ici 0)):=
          xp _ hg.tendsto ((qc.continuousAt.eventually (v1 W)).mono
              fun v (H:0<v.1)=>neg_nonneg.mpr (log_nonpos H.le v.2.2))
        have a9:Tendsto (fun v:qI=>g (-Real.log v.1)) (nhds u) (nhds (f u)):=by
          simp only[f,G,↓reduceIte]
          exact(Q (-Real.log u.1) (neg_nonneg.mpr (log_nonpos W.le u.2.2))).tendsto.comp a3
        exact a9.congr' ((qc.continuousAt.eventually
          (v1 W)).mono fun v (H:0<v.1)=>by simp only[f,H.ne',↓reduceIte])
    have I:zV (fun u:qI=>(f u:qa)):=fun l i h=>by
      have P:0 < i.1:=jE l.2.1 h;have aa:0 ≤ -Real.log i.1:=neg_nonneg.mpr (log_nonpos P.le i.2.2)
      by_cases a2:l.1=0
      · simp only[f,a2,↓reduceIte,P.ne',i0];exact d _ aa
      · have al:0<l.1:=qy l.2.1 (Ne.symm a2)
        simp only[f,a2,P.ne',↓reduceIte];exact b _ _ aa (neg_lt_neg (log_lt_log al h)) (d _ aa)
    have B:f i0=i0:=by simp[f,i0]
    have S:f i1=i1:=by simp[f,i1,T]
    let φ:=v6 f a4 I B S;have K : ∀u,φ u=f u:=fun _=>rfl;refine⟨φ,I,B,S,?_⟩
    ext⟨x,y⟩
    obtain⟨u,rfl⟩ : ∃u,φ u=x:=⟨φ.symm x,φ.apply_symm_apply x⟩
    obtain⟨v,rfl⟩ : ∃v,φ v=y:=⟨φ.symm y,φ.apply_symm_apply y⟩
    have O:(qk φ ve) (φ u,φ v)=f (ve (u,v)):=by
      change φ (ve (φ.symm (φ u),φ.symm (φ v)))=f (ve (u,v))
      rw[φ.symm_apply_apply,φ.symm_apply_apply];rfl
    rw[O,K,K];by_cases G:u.1=0
    · have a8:u=i0:=qb G
      have ac:ve (u,v)=i0:=qb (by change u.1*v.1=0;rw[G,zero_mul]);rw[ac,a8,B,(hz _).1]
    · by_cases H:v.1=0
      · have R:v=i0:=qb H
        have ac:ve (u,v)=i0:=qb (by change u.1*v.1=0;rw[H,mul_zero]);rw[ac,R,B,(hz _).2]
      · have W:0<u.1:=qy u.2.1 (Ne.symm G)
        have Y:0<v.1:=qy v.2.1 (Ne.symm H);have az:u.1*v.1≠0:=mul_ne_zero G H
        have au:f (ve (u,v))=g (-Real.log (u.1*v.1)):=zL az;have am:f u=g (-Real.log u.1):=zL G
        have ar:f v=g (-Real.log v.1):=zL H;rw[au,am,ar]
        rw[log_mul G H,neg_add,a _ _ (neg_nonneg.mpr (log_nonpos W.le u.2.2))
            (neg_nonneg.mpr (log_nonpos Y.le v.2.2))]
private def xr (m : zY 0 1) : Set qa :=
 {r∈qd (0:qa) 1|m (qg r,qg r)=qg r}
private theorem x8 {m : zY 0 1} {x : qI} : x.1 ∈ xr m ↔ m (x, x) = x := by
 refine⟨fun h=>by simpa[zu x] using h.2,fun h=>⟨x.2,by simpa[zu x] using h⟩⟩
private theorem kq (m : zY 0 1) : zI (xr m) :=
 isClosed_Icc.inter (jn (m.continuous.comp (qU.prodMk qU)) qU)
private theorem k6 {m : zY 0 1} (b : qK m i1) (a : qA m i0) : (0 : qa) ∈ xr m ∧ (1 : qa) ∈ xr m :=
 ⟨x8.mpr (a i0).1,x8.mpr (b.2 i1).1⟩
private noncomputable def jG {m : zY 0 1} (j : qK m i1) (i : qA m i0)
    {b g : qa} (a : b ∈ xr m) (c : g ∈ xr m) (_ : b < g) :
    zY b g where
  toFun p :=
    let x : qI := ⟨p.1.1, a.1.1.trans p.1.2.1, p.1.2.2.trans c.1.2⟩
    let y : qI := ⟨p.2.1, a.1.1.trans p.2.2.1, p.2.2.2.trans c.1.2⟩
    ⟨(m (x, y)).1, by
      have l : qI := ⟨b, a.1⟩
      have d : m (⟨b, a.1⟩, ⟨b, a.1⟩) = ⟨b, a.1⟩ := x8.mp a
      obtain ⟨_, f, h⟩ := zU j i
      have k := (h ⟨b, a.1⟩ x ⟨b, a.1⟩ p.1.2.1).trans (f x ⟨b, a.1⟩ y p.2.2.1)
      rwa [d] at k,
     ((zU j i).1 x y).trans ((ql _ _).trans p.1.2.2)⟩
  continuous_toFun := qi (qc.comp (m.continuous.comp
    ((qi (qc.comp qD) _).prodMk
     (qi (qc.comp qz) _)))) _
private theorem kD {m : zY 0 1} (O : qK m i1) (P : qA m i0)
    {b f : qa} (j : b ∈ xr m) (i : f ∈ xr m) (a : b < f)
    (R : ∀ r ∈ vF b f, r ∉ xr m) :
    let G := jG O P j i a
    ((∀ x : qI, b < x.1 → x.1 < f → b < (m (x, x)).1) ∧
      ∃ I : qI ≃ₜ qd b f, zV (fun u : qI => (I u : qa)) ∧
        (I i0 : qa) = b ∧ (I i1 : qa) = f ∧ qk I ve = G) ∨
    ((∃ x : qI, b < x.1 ∧ x.1 < f ∧ (m (x, x)).1 = b) ∧
      ∃ I : qI ≃ₜ qd b f, zV (fun u : qI => (I u : qa)) ∧
        (I i0 : qa) = b ∧ (I i1 : qa) = f ∧ qk I vu = G) := by
 intro G;let h:=zg a;let ea:qd b f:=⟨b,qE b,a.le⟩;let Z:qd b f:=⟨f,a.le,qE f⟩
 have C:m (⟨b,j.1⟩,⟨b,j.1⟩)=⟨b,j.1⟩:=x8.mp j;have D:m (⟨f,i.1⟩,⟨f,i.1⟩)=⟨f,i.1⟩:=x8.mp i
 let d (x:qd b f):qI:=⟨x.1,j.1.1.trans x.2.1,x.2.2.trans i.1.2⟩
 have c : ∀x y:qd b f,(G (x,y)).1=(m (d x,d y)).1:=fun _ _=>rfl;have t:qK G Z:=by
  refine⟨fun x y z=>qb (by
   simp only[c]
   exact qq qn (O.1 (d x) (d y) (d z))),
   fun x=>⟨qb (by
    rw[c]
    exact qq qn ((xO O P D).1 (d x) x.2.2).1),
    qb (by
    rw[c]
    exact qq qn ((xO O P D).1 (d x) x.2.2).2)⟩⟩
 have w:qA G ea:=fun x=> ⟨qb (by
  rw[c]
  exact qq qn ((xO O P C).2 (d x) x.2.1).1),
  qb (by
   rw[c]
   exact qq qn ((xO O P C).2 (d x) x.2.1).2)⟩
 let m0:=qk h G;have l:qK m0 i1:=z9 a▸qG h t;have B:qA m0 i0:=xg a▸zj h w
 have J : ∀u:qI,0<u.1→u.1<1→m0 (u,u)≠u:=fun u L U k=>by
  let x:=h.symm u;have N:x.1∈vF b f:=by
   dsimp[x,h,zg];exact⟨by nlinarith [zH.mpr a],by nlinarith [zH.mpr a]⟩
  have V:G (x,x)=x:=h.injective (by simpa[m0,qk,x] using k)
  have W:m (d x,d x)=d x:=qb (by rw[←c];exact qq qn V)
  exact R x.1 N (x8.mpr W)
 have g:zV (fun u:qI=>(h.symm u:qa)):=
  fun q o (T:q.1<o.1)=>by change b+(f-b)*q.1<b+(f-b)*o.1;nlinarith
 rcases kz l B J with
  ⟨Q,φ,A,F,E,v⟩|⟨⟨u,L,n⟩,φ,A,F,E,v⟩
 · left;refine⟨fun x M S=> ?_,φ.trans h.symm,fun q o T=>g (A T),?_,?_,?_⟩
   · let u:=h ⟨x.1,M.le,S.le⟩
     have L:0<u.1:=k0 (zH.mpr M) (zH.mpr a);have Y:=Q u L
     have X:h.symm u=⟨x.1,M.le,S.le⟩:=h.symm_apply_apply _
     have:(m0 (u,u)).1=((m (x,x)).1-b)/(f-b):=by
      change (h (G (h.symm u,h.symm u))).1=_;rw[X];rfl
     rw[this,div_pos_iff_of_pos_right (zH.mpr a)] at Y;linarith
   · rw[zl,F];change b+(f-b)*(0:qa)=b;ring
   · rw[zl,E];change b+(f-b)*(1:qa)=f;ring
   · ext p
     have k:=qq (fun op:zY 0 1=>h.symm (op (h p.1,h p.2))) v
     dsimp only[m0,qk,ContinuousMap.coe_mk] at k
     rw[h.symm_apply_apply,h.symm_apply_apply,h.symm_apply_apply] at k;exact qq qn k
 · right
   have U:u.1<1:=qy u.2.2 fun h1=>by
    have:u=i1:=qb h1;rw[this,(l.2 i1).1] at n;exact one_ne_zero (qq qn n)
   let x0:=h.symm u;have s:b<x0.1∧x0.1 < f:=by
    dsimp[x0,h,zg];exact⟨by nlinarith [zH.mpr a],by nlinarith [zH.mpr a]⟩
   have H:(m (⟨x0.1,j.1.1.trans x0.2.1,x0.2.2.trans i.1.2⟩,
    ⟨x0.1,j.1.1.trans x0.2.1,x0.2.2.trans i.1.2⟩)).1=b:=by
    have K:((m (⟨x0.1,j.1.1.trans x0.2.1,x0.2.2.trans i.1.2⟩,
     ⟨x0.1,j.1.1.trans x0.2.1,x0.2.2.trans i.1.2⟩)).1-b)/(f-b)=0:=
     qq qn n
    rw[div_eq_zero_iff] at K;rcases K with h1|h2<;>linarith
   refine⟨⟨⟨x0.1,j.1.1.trans x0.2.1,x0.2.2.trans i.1.2⟩,s.1,s.2,H⟩,
    φ.trans h.symm,fun q o T=>g (A T),?_,?_,?_⟩
   · rw[zl,F];change b+(f-b)*(0:qa)=b;ring
   · rw[zl,E];change b+(f-b)*(1:qa)=f;ring
   · ext p
     have k:=qq (fun op:zY 0 1=>h.symm (op (h p.1,h p.2))) v
     dsimp only[m0,qk,ContinuousMap.coe_mk] at k
     rw[h.symm_apply_apply,h.symm_apply_apply,h.symm_apply_apply] at k;exact qq qn k
private noncomputable def qM (E : Set qa) (r : qa) : qa := sSup (E ∩ qd 0 r)
private noncomputable def qS (E : Set qa) (r : qa) : qa := sInf (E ∩ qd r 1)
private theorem zt {E : Set qa} (f : zI E) (t : (0 : qa) ∈ E) (q : (1 : qa) ∈ E)
 {r : qa} (p : r ∈ qd (0 : qa) 1) (j : r ∉ E) : qM E r ∈ E ∧ qS E r ∈ E ∧
 0 ≤ qM E r ∧ qM E r < r ∧ r < qS E r ∧ qS E r ≤ 1 ∧ (∀ s ∈ vF (qM E r) (qS E r), s ∉ E) := by
 have i:(E∩qd 0 r).Nonempty:=⟨0,t,qE 0,p.1⟩;have d:BddAbove (E∩qd 0 r):=⟨r,fun _ h=>h.2.2⟩
 have a:qM E r∈E∩qd 0 r:=(f.inter isClosed_Icc).csSup_mem i d
 have k:(E∩qd r 1).Nonempty:=⟨1,q,p.2,qE 1⟩;have c:BddBelow (E∩qd r 1):=⟨r,fun _ h=>h.2.1⟩
 have b:qS E r∈E∩qd r 1:=(f.inter isClosed_Icc).csInf_mem k c
 have g:qM E r < r:=qy a.2.2 fun h=>j (h▸a.1);have m:r<qS E r:=qy b.2.1 fun h=>j (h.symm▸b.1)
 refine⟨a.1,b.1,a.2.1,g,m,b.2.2,fun s hs l=> ?_⟩
 rcases qv s r with n|o
 · exact hs.1.not_ge (kG d ⟨l,a.2.1.trans hs.1.le,n⟩)
 · exact hs.2.not_ge (csInf_le c ⟨l,o,hs.2.le.trans b.2.2⟩)
private theorem vX {E : Set qa} (i : zI E) (w : (0 : qa) ∈ E) (v : (1 : qa) ∈ E)
 {g f r : qa} (n : g ∈ E) (l : f ∈ E) (c : 0 ≤ g) (b : f ≤ 1)
 (a : ∀ s ∈ vF g f, s ∉ E) (d : r ∈ vF g f) : qM E r = g ∧ qS E r = f := by
 have j:r∈qd (0:qa) 1:=⟨c.trans d.1.le,d.2.le.trans b⟩;obtain⟨k,t,_,o,p,_,u⟩:=zt i w v j (a r d)
 refine⟨qZ ?_ (kG ⟨r,fun _ h=>h.2.2⟩ ⟨n,c,d.1.le⟩),
  qZ (csInf_le ⟨r,fun _ h=>h.2.1⟩ ⟨l,d.2.le,b⟩) ?_⟩
 · by_contra q;exact a _ ⟨qH q,o.trans d.2⟩ k
 · by_contra m;exact a _ ⟨d.1.trans p,qH m⟩ t
private theorem vU {m : zY 0 1} (k : qK m i1) (l : qA m i0) : zD m := by
 intro x y;by_cases b : ∃e∈xr m,min x.1 y.1≤e∧e≤max x.1 y.1
 · obtain⟨e,he,A,B⟩:=b
   have j:m (⟨e,he.1⟩,⟨e,he.1⟩)=⟨e,he.1⟩:=x8.mp he;have n:(x.1≤e∧e≤y.1)∨(y.1≤e∧e≤x.1):=by
    rcases qv x.1 y.1 with h|h
    · left;exact⟨by rwa[qo h] at A,by rwa[qf h] at B⟩
    · right;exact⟨by rwa[qh h] at A,by rwa[qm h] at B⟩
   rw[xW k l j n,xW k l j n.symm];exact qb (jv x.1 y.1)
 · have s:x.1∉xr m:=fun hx=>b ⟨x.1,hx,ql _ _,qp _ _⟩
   obtain⟨w,t⟩:=k6 k l;obtain⟨c,d,C,f,i,D,o⟩:=zt (kq m) w t x.2 s
   have p:qM (xr m) x.1<y.1:=qH fun v=> b ⟨_,c,by rwa[qh (v.trans f.le)],
    f.le.trans (qp _ _)⟩
   have u:y.1<qS (xr m) x.1:=qH fun q=> b ⟨_,d,(ql _ _).trans i.le,
    by rwa[qf (i.le.trans q)]⟩
   have a:qM (xr m) x.1<qS (xr m) x.1:=f.trans i
   let xG:qd (qM (xr m) x.1) (qS (xr m) x.1):=⟨x.1,f.le,i.le⟩
   let yG:qd (qM (xr m) x.1) (qS (xr m) x.1):=⟨y.1,p.le,u.le⟩;have g:zD (jG k l c d a):=by
    rcases kD k l c d a o with
     ⟨_,r,_,_,_,hψ⟩|⟨_,r,_,_,_,hψ⟩
    · rw[←hψ];exact xj r k2
    · rw[←hψ];exact xj r k1
   exact qb (by
    change ((jG k l c d a) (xG,yG)).1 =((jG k l c d a) (yG,xG)).1
    exact qq qn (g xG yG))
private theorem Qc {m : zY 0 1} (d : qK m i0) (b : qA m i1) : zD m := by
 have c:qK (qk qL m) i1:=xR▸qG qL d;have f:qA (qk qL m) i0:=xS▸zj qL b;have a:=xj qL.symm (vU c f)
 rwa[zn] at a
private def q0 (m : zY 0 1) : Set qa :=
 {r∈qd (0:qa) 1|m (qg r,qg r)=qg r}
private theorem q5 {m : zY 0 1} {x : qI} :
    x.1 ∈ q0 m ↔ m (x, x) = x := x8
private theorem xu (m : zY 0 1) : zI (q0 m) := kq m
private theorem vg {m : zY 0 1} (q : qK m i0) (p : qA m i1) : zD m ∧
 (∀ x y : qI, max x.1 y.1 ≤ (m (x, y)).1) ∧
 (∀ x y₁ y₂ : qI, y₁.1 ≤ y₂.1 → (m (x, y₁)).1 ≤ (m (x, y₂)).1) ∧
 (∀ b c y : qI, b.1 ≤ c.1 → (m (b, y)).1 ≤ (m (c, y)).1) ∧ (∀ e x y : qI, m (e, e) = e →
 ((x.1 ≤ e.1 ∧ e.1 ≤ y.1) ∨ (y.1 ≤ e.1 ∧ e.1 ≤ x.1)) → m (x, y) = qW (x, y)) := by
 let t:=qk qL m;have i:qK t i1:=xR▸qG qL q;have g:qA t i0:=xS▸zj qL p;obtain⟨l,k,n⟩:=zU i g
 have a : ∀x y:qI,(t (qL x,qL y)).1=1-(m (x,y)).1:=fun x y=>by
  change (qL (m (qL.symm (qL x),qL.symm (qL y)))).1=1-(m (x,y)).1
  rw[qL.symm_apply_apply,qL.symm_apply_apply,xl]
 refine⟨Qc q p,fun x y=> ?_,fun x y₁ y₂ hy=> ?_,fun b c y hx=> ?_,fun e x y he j=> ?_⟩
 · have h:=l (qL x) (qL y)
   rw[a,xl,xl] at h
   exact q4 (by linarith [h.trans (ql _ _)])
    (by linarith [h.trans (qR _ _)])
 · have h:=k (qL x) (qL y₂) (qL y₁)
    (by rw[xl,xl];linarith)
   rw[a,a] at h;linarith
 · have h:=n (qL c) (qL b) (qL y)
    (by rw[xl,xl];linarith)
   rw[a,a] at h;linarith
 · have o:t (qL e,qL e)=qL e:=by
    change qL (m (qL.symm (qL e),qL.symm (qL e)))=qL e;rw[qL.symm_apply_apply,he]
   have f:((qL x).1≤(qL e).1∧(qL e).1≤(qL y).1) ∨
    ((qL y).1≤(qL e).1∧(qL e).1≤(qL x).1):=by
    simp only[xl];rcases j with ⟨h1,h2⟩|⟨h1,h2⟩
    · right;exact⟨by linarith,by linarith⟩
    · left;exact⟨by linarith,by linarith⟩
   have h:(t (qL x,qL y)).1=min (qL x).1 (qL y).1:=qq qn (xW i g o f);rw[a,xl,xl] at h
   apply qb;change (m (x,y)).1=max x.1 y.1;rcases qv x.1 y.1 with d|d
   · rw[qh (by linarith)] at h;rw[qf d];linarith
   · rw[qo (by linarith)] at h;rw[qm d];linarith
private noncomputable def z6 {m : zY 0 1} (j : qK m i0) (i : qA m i1)
    {h b : qa} (d : h ∈ q0 m) (a : b ∈ q0 m) (_ : h < b) :
    zY h b where
  toFun p :=
    let x : qI := ⟨p.1.1, d.1.1.trans p.1.2.1, p.1.2.2.trans a.1.2⟩
    let y : qI := ⟨p.2.1, d.1.1.trans p.2.2.1, p.2.2.2.trans a.1.2⟩
    ⟨(m (x, y)).1,
      p.1.2.1.trans ((qp x.1 y.1).trans ((vg j i).2.1 x y)), by
      have c : m (⟨b, a.1⟩, ⟨b, a.1⟩) = ⟨b, a.1⟩ := q5.mp a
      obtain ⟨_, _, f, g, _⟩ := vg j i
      have k := (g x ⟨b, a.1⟩ y p.1.2.2).trans (f ⟨b, a.1⟩ y ⟨b, a.1⟩ p.2.2.2)
      rwa [c] at k⟩
  continuous_toFun := qi (qc.comp (m.continuous.comp
    ((qi (qc.comp qD) _).prodMk
     (qi (qc.comp qz) _)))) _
private theorem ju {m : zY 0 1} (U : qK m i0) (V : qA m i1)
    {g f : qa} (c : g ∈ q0 m) (b : f ∈ q0 m) (F : g < f)
    (K : ∀ r ∈ vF g f, r ∉ q0 m) :
    let s := z6 U V c b F
    ((∀ x : qI, g < x.1 → x.1 < f → (m (x, x)).1 < f) ∧
      ∃ q : qI ≃ₜ qd g f, zV (fun u : qI => (q u : qa)) ∧
        (q i0 : qa) = g ∧ (q i1 : qa) = f ∧ qk q za = s) ∨
    ((∃ x : qI, g < x.1 ∧ x.1 < f ∧ (m (x, x)).1 = f) ∧
      ∃ q : qI ≃ₜ qd g f, zV (fun u : qI => (q u : qa)) ∧
        (q i0 : qa) = g ∧ (q i1 : qa) = f ∧ qk q xv = s) := by
 intro s;let t:=qk qL m;have B:qK t i1:=xR▸qG qL U;have A:qA t i0:=xS▸zj qL V;have o:1-f∈xr t:=by
  have Y:m (⟨f,b.1⟩,⟨f,b.1⟩)=⟨f,b.1⟩:=q5.mp b;have Q:t (qL ⟨f,b.1⟩,qL ⟨f,b.1⟩)=qL ⟨f,b.1⟩:=by
   change qL (m (qL.symm (qL _),qL.symm (qL _)))=_;rw[qL.symm_apply_apply,Y]
  have:=x8.mpr Q;rwa[xl] at this
 have l:1-g∈xr t:=by
  have Z:m (⟨g,c.1⟩,⟨g,c.1⟩)=⟨g,c.1⟩:=q5.mp c;have O:t (qL ⟨g,c.1⟩,qL ⟨g,c.1⟩)=qL ⟨g,c.1⟩:=by
   change qL (m (qL.symm (qL _),qL.symm (qL _)))=_;rw[qL.symm_apply_apply,Z]
  have:=x8.mpr O;rwa[xl] at this
 have n:1-f<1-g:=by linarith
 have E : ∀r∈vF (1-f) (1-g),r∉xr t:=fun r I M=>by
  have d:r∈qd (0:qa) 1:=M.1;have N:t (⟨r,d⟩,⟨r,d⟩)=⟨r,d⟩:=x8.mp M
  have R:m (qL ⟨r,d⟩,qL ⟨r,d⟩)=qL ⟨r,d⟩:=by
   have W:qL (m (qL.symm ⟨r,d⟩,qL.symm ⟨r,d⟩))=⟨r,d⟩:=N;rw[jb] at W;have X:=qq qL.symm W
   rw[qL.symm_apply_apply] at X;rwa[jb] at X
  exact K (1-r) ⟨by linarith [I.2],by linarith [I.1]⟩
   (by have:=q5.mpr R;rwa[xl] at this)
 let a:qd (1-f) (1-g)≃ₜqd g f:=
  { toFun := fun x => ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
    invFun:=fun y=>⟨1-y.1,by linarith [y.2.2],by linarith [y.2.1]⟩
    left_inv:=fun x=>qb (by dsimp;ring)
    right_inv:=fun y=>qb (by dsimp;ring)
    continuous_toFun:=qi (qe.sub qc) _
    continuous_invFun:=qi (qe.sub qc) _}
 rcases kD B A o l n E with
  ⟨J,φ,w,D,C,v⟩|⟨⟨y,a0,a2,L⟩,φ,w,D,C,v⟩
 · left
   let q:=qL.trans (φ.trans a);refine⟨fun x a1 a4=> ?_,q,fun i h hu=> ?_,?_,?_,?_⟩
   · have hp:=J (qL x) (by rw[xl];linarith) (by rw[xl];linarith)
     have a3:(t (qL x,qL x)).1=1-(m (x,x)).1:=by
      change (qL (m (qL.symm (qL x),qL.symm (qL x)))).1=_;rw[qL.symm_apply_apply,xl]
     linarith
   · change 1-(φ (qL i):qa)<1-(φ (qL h):qa)
     have:(qL h:qa)<(qL i:qa):=by
      have T:i.1<h.1:=hu;rw[xl,xl];linarith
     linarith [w this]
   · change 1-(φ (qL i0):qa)=g;rw[xR,C];ring
   · change 1-(φ (qL i1):qa)=f;rw[xS,D];ring
   · ext p
     have P:(a ((qk φ ve) (a.symm p.1,a.symm p.2))).1 =
      (a ((jG B A o l n) (a.symm p.1,a.symm p.2))).1:=
      qq (fun op:zY (1-f) (1-g)=>(a (op (a.symm p.1,a.symm p.2))).1) v
     have S:((qk q za) p).1 =
      (a ((qk φ ve) (a.symm p.1,a.symm p.2))).1:=by
      rw[←vE]
      change (a (φ (qL (qL (ve (qL.symm (qL.symm (φ.symm (a.symm p.1))),
       qL.symm (qL.symm (φ.symm (a.symm p.2))))))))).1=_
      have k : ∀u:qI,qL (qL u)=u:=fun u=>by
       simpa[jb] using qL.symm_apply_apply u
      have j : ∀u:qI,qL.symm (qL.symm u)=u:=fun u=>by
       simp only[jb];exact k u
      rw[j,j,k];rfl
     have I:(a ((jG B A o l n) (a.symm p.1,a.symm p.2))).1 =
      (s p).1:=by
      change 1-(0+1-(m (⟨0+1-(1-p.1.1),_⟩,⟨0+1-(1-p.2.1),_⟩)).1)=(s p).1
      have H:(⟨0+1-(1-p.1.1),by linarith [p.1.2.1,c.1.1],by linarith [p.1.2.2,b.1.2]⟩:qI) =
       ⟨p.1.1,c.1.1.trans p.1.2.1,p.1.2.2.trans b.1.2⟩:=qb (by ring)
      have G:(⟨0+1-(1-p.2.1),by linarith [p.2.2.1,c.1.1],by linarith [p.2.2.2,b.1.2]⟩:qI) =
       ⟨p.2.1,c.1.1.trans p.2.2.1,p.2.2.2.trans b.1.2⟩:=qb (by ring)
      rw[H,G];change 1-(0+1-(s p).1)=(s p).1;ring
     exact S.trans (P.trans I)
 · right
   let q:=qL.trans (φ.trans a)
   refine⟨⟨qL y,by rw[xl];linarith,by rw[xl];linarith,?_⟩,
    q,fun i h hu=> ?_,?_,?_,?_⟩
   · simp only[t,qk,ContinuousMap.coe_mk,jb,xl] at L
     have:qL (qL y)=y:=qL.apply_symm_apply y;linarith
   · change 1-(φ (qL i):qa)<1-(φ (qL h):qa)
     have:(qL h:qa)<(qL i:qa):=by
      have T:i.1<h.1:=hu;rw[xl,xl];linarith
     linarith [w this]
   · change 1-(φ (qL i0):qa)=g;rw[xR,C];ring
   · change 1-(φ (qL i1):qa)=f;rw[xS,D];ring
   · ext p
     have P:(a ((qk φ vu) (a.symm p.1,a.symm p.2))).1 =
      (a ((jG B A o l n) (a.symm p.1,a.symm p.2))).1:=
      qq (fun op:zY (1-f) (1-g)=>(a (op (a.symm p.1,a.symm p.2))).1) v
     have S:((qk q xv) p).1 =
      (a ((qk φ vu) (a.symm p.1,a.symm p.2))).1:=by
      rw[←vD]
      change (a (φ (qL (qL (vu (qL.symm (qL.symm (φ.symm (a.symm p.1))),
       qL.symm (qL.symm (φ.symm (a.symm p.2))))))))).1=_
      have k : ∀u:qI,qL (qL u)=u:=fun u=>by
       simpa[jb] using qL.symm_apply_apply u
      have j : ∀u:qI,qL.symm (qL.symm u)=u:=fun u=>by
       simp only[jb];exact k u
      rw[j,j,k];rfl
     have I:(a ((jG B A o l n) (a.symm p.1,a.symm p.2))).1 =
      (s p).1:=by
      change 1-(0+1-(m (⟨0+1-(1-p.1.1),_⟩,⟨0+1-(1-p.2.1),_⟩)).1)=(s p).1
      have H:(⟨0+1-(1-p.1.1),by linarith [p.1.2.1,c.1.1],by linarith [p.1.2.2,b.1.2]⟩:qI) =
       ⟨p.1.1,c.1.1.trans p.1.2.1,p.1.2.2.trans b.1.2⟩:=qb (by ring)
      have G:(⟨0+1-(1-p.2.1),by linarith [p.2.2.1,c.1.1],by linarith [p.2.2.2,b.1.2]⟩:qI) =
       ⟨p.2.1,c.1.1.trans p.2.2.1,p.2.2.2.trans b.1.2⟩:=qb (by ring)
      rw[H,G];change 1-(0+1-(s p).1)=(s p).1;ring
     exact S.trans (P.trans I)
private noncomputable def z0 (b : Bool) (a c x y : qa) : qa :=
  if b then min c (x + y - a)
  else a + (x - a) + (y - a) - (x - a) * (y - a) / (c - a)
private theorem jS (b : Bool) (a c x y : qa) : z0 b a c x y = z0 b a c y x := by
 dsimp[z0];split_ifs<;>[congr 1;skip]<;>ring
private theorem x6 (b : Bool) {a c x y : qa} (d : a < c) (g : x ∈ qd a c) (f : y ∈ qd a c) :
 max x y ≤ z0 b a c x y ∧ z0 b a c x y ≤ c := by
 have hd:0<c-a:=zH.mpr d;dsimp[z0];split_ifs
 · exact⟨q4 (ze g.2 (by linarith [f.1])) (ze f.2 (by linarith [g.1])),
    ql _ _⟩
 · have i:(x-a)*(y-a)/(c-a)≤y-a:=
    (div_le_iff₀ hd).mpr (by rw[mul_comm];exact zZ (by linarith [g.2]) (by linarith [f.1]))
   have j:(x-a)*(y-a)/(c-a)≤x-a:=(div_le_iff₀ hd).mpr (zZ (by linarith [f.2]) (by linarith [g.1]))
   have h:a+(x-a)+(y-a)-(x-a)*(y-a)/(c-a)≤c:=by
    have:c-(a+(x-a)+(y-a)-(x-a)*(y-a)/(c-a)) =
     (c-x)*(c-y)/(c-a):=by field_simp;ring
    linarith [qV (zk (zo.mpr g.2) (zo.mpr f.2)) hd.le]
   exact⟨q4 (by linarith) (by linarith),h⟩
private theorem jR (b : Bool) {a c y : qa} (_ : a < c) (d : y ≤ c) : z0 b a c a y = y := by
 dsimp[z0];split_ifs
 · rw[qh (by linarith)];ring
 · simp
private theorem j4 (b : Bool) {d c y : qa} (a : d < c) (f : d ≤ y) : z0 b d c c y = c := by
 dsimp[z0];split_ifs
 · exact qo (by linarith)
 · have hd:c-d≠0:=sub_ne_zero.mpr a.ne';field_simp;ring
private theorem kx (b : Bool) {c a x y z : qa} (d : c < a) (g : x ∈ qd c a) (f : z ∈ qd c a) :
 z0 b c a (z0 b c a x y) z = z0 b c a x (z0 b c a y z) := by
 have hd:a-c≠0:=sub_ne_zero.mpr d.ne';dsimp[z0];split_ifs
 · rcases qv a (x+y-c) with h1|h1 <;>
    rcases qv a (y+z-c) with h2|h2
   · rw[qo h1,qo h2,qo (by linarith [f.1]),
      qo (by linarith [g.1])]
   · rw[qo h1,qh h2,qo (by linarith [f.1]),
      qo (by linarith [f.1])]
   · rw[qh h1,qo h2,qo (by linarith [g.1]),
      qo (by linarith [g.1])]
   · rw[qh h1,qh h2];congr 1;ring
 · field_simp;ring
private noncomputable def qQ (E : Set qa) (a : qa → Bool) (x y : qa) : qa :=
 @ite _ (∃e∈E,min x y≤e∧e≤max x y) (qY _) (max x y) (z0 (a (qM E x)) (qM E x) (qS E x) x y)
private theorem zB {E : Set qa} (s : zI E) (J : (0 : qa) ∈ E) (I : (1 : qa) ∈ E)
 (g : qa → Bool) {c d x y : qa} (p : c ∈ E) (n : d ∈ E) (t : 0 ≤ c) (o : d ≤ 1)
 (b : c < d) (i : ∀ r ∈ vF c d, r ∉ E) (j : x ∈ qd c d) (m : y ∈ qd c d) :
 qQ E g x y = z0 (g c) c d x y := by
 dsimp[qQ];split_ifs with f
 · obtain⟨e,he,k,l⟩:=f
   have A:e=c∨e=d:=by
    by_contra u
    have C:c<e:=qy ((ze j.1 m.1).trans k) fun h=>u (zA h.symm)
    have w:e<d:=qy (l.trans (q4 j.2 m.2)) fun h=>u (z1 h);exact i e ⟨C,w⟩ he
   rcases A with rfl|rfl
   · rcases qv x y with a|a
     · have B:x=e:=qZ (by rwa[qo a] at k) j.1;subst B;rw[qf a,jR _ b m.2]
     · have v:y=e:=qZ (by rwa[qh a] at k) m.1;subst v;rw[qm a,jS,jR _ b j.2]
   · rcases qv x y with a|a
     · have D:y=e:=qZ m.2 (by rwa[qf a] at l);subst D;rw[qf a,jS,j4 _ b j.1]
     · have F:x=e:=qZ j.2 (by rwa[qm a] at l);subst F;rw[qm a,j4 _ b m.1]
 · have q:x∈vF c d:=⟨qy j.1 fun h=>f ⟨c,p,h▸ql x y,h▸qp x y⟩,
    qy j.2 fun h=>f ⟨d,n,h.symm▸ql x y,h.symm▸qp x y⟩⟩
   obtain⟨G,H⟩:=vX s J I p n t o i q;rw[G,H]
private theorem kb {E : Set qa} (f : zI E) (r : (0 : qa) ∈ E) (p : (1 : qa) ∈ E)
 (a : qa → Bool) {x y : qa} (s : x ∈ qd (0 : qa) 1) (_ : y ∈ qd (0 : qa) 1) :
 qQ E a x y = qQ E a y x := by
 by_cases b : ∃e∈E,min x y≤e∧e≤max x y
 · have i : ∃e∈E,min y x≤e∧e≤max y x:=by
    rwa[jv y x,kc y x]
   exact(qO b).trans ((kc x y).trans (qO i).symm)
 · have q:x∉E:=fun h=>b ⟨x,h,ql _ _,qp _ _⟩
   obtain⟨j,k,l,c,d,m,g⟩:=zt f r p s q
   have o:qM E x<y:=qH fun h=> b ⟨_,j,by rwa[qh (h.trans c.le)],c.le.trans (qp _ _)⟩
   have n:y<qS E x:=qH fun h=> b ⟨_,k,(ql _ _).trans d.le,by rwa[qf (d.le.trans h)]⟩
   rw[zB f r p a j k l m (c.trans d) g ⟨c.le,d.le⟩ ⟨o.le,n.le⟩,zB f r p a j k l m (c.trans d) g
    ⟨o.le,n.le⟩ ⟨c.le,d.le⟩,
    jS]
private theorem vb {E : Set qa} (f : zI E) (s : (0 : qa) ∈ E) (q : (1 : qa) ∈ E)
 (a : qa → Bool) {x y : qa} (p : x ∈ qd (0 : qa) 1) (r : y ∈ qd (0 : qa) 1) :
 max x y ≤ qQ E a x y ∧ qQ E a x y ≤ 1 := by
 dsimp[qQ];split_ifs with b
 · exact⟨qE _,q4 p.2 r.2⟩
 · have i:x∉E:=fun h=>b ⟨x,h,ql _ _,qp _ _⟩
   obtain⟨g,m,_,c,d,j,_⟩:=zt f s q p i
   have o:qM E x<y:=qH fun h=> b ⟨_,g,by rwa[qh (h.trans c.le)],c.le.trans (qp _ _)⟩
   have n:y<qS E x:=qH fun h=> b ⟨_,m,(ql _ _).trans d.le,by rwa[qf (d.le.trans h)]⟩
   obtain⟨l,k⟩:=x6 (a (qM E x)) (c.trans d) ⟨c.le,d.le⟩ ⟨o.le,n.le⟩;exact⟨l,k.trans j⟩
private noncomputable def ja {E : Set qa} (j : zI E)
    (R : (0 : qa) ∈ E) (Q : (1 : qa) ∈ E) (d : qa → Bool) : zY 0 1 where
  toFun p := ⟨qQ E d p.1.1 p.2.1,
    p.1.2.1.trans ((qp _ _).trans
      (vb j R Q d p.1.2 p.2.2).1),
    (vb j R Q d p.1.2 p.2.2).2⟩
  continuous_toFun := by
    rw [zF]
    rintro ⟨c, K⟩
    rw [ContinuousAt, x1, q7]
    intro P H
    have C : ∀ (b : Bool) (L N : qa), L < N →
        Continuous (fun q : qI × qI => z0 b L N q.1.1 q.2.1) := fun b L N _ => by
      dsimp [z0]; split_ifs
      · exact qe.min (((qc.comp qD).add
          (qc.comp qz)).sub qe)
      · exact ((qe.add ((qc.comp qD).sub
          qe)).add ((qc.comp qz).sub
          qe)).sub ((((qc.comp qD).sub
          qe).mul ((qc.comp qz).sub
          qe)).div_const _)
    have J : ∀ a b : qI, a.1 < b.1 →
        ∃ m > 0, ∀ u v : qI, |u.1 - a.1| < m → |v.1 - b.1| < m →
          |qQ E d u.1 v.1 - qQ E d a.1 b.1| < P := fun a b av => by
      by_cases a1 : ∃ e ∈ E, a.1 < e ∧ e < b.1
      · obtain ⟨e, he, aE, aB⟩ := a1
        let m := min (P / 2) (min (e - a.1) (b.1 - e))
        have W : 0 < m := vA (x4 H) (vA (zH.mpr aE) (zH.mpr aB))
        have F : qQ E d a.1 b.1 = b.1 := by
          dsimp [qQ]; rw [qO ⟨e, he, by rw [qo av.le]; exact aE.le,
            by rw [qf av.le]; exact aB.le⟩, qf av.le]
        refine ⟨m, W, fun u v hu hv => ?_⟩
        have V : u.1 < e := by
          have aZ : m ≤ e - a.1 := (qR _ _).trans (ql _ _)
          linarith [(jr.mp hu).2]
        have an : e < v.1 := by
          have aV : m ≤ b.1 - e := (qR _ _).trans (qR _ _)
          linarith [(jr.mp hv).1]
        have aQ : qQ E d u.1 v.1 = v.1 := by
          dsimp [qQ]; rw [qO ⟨e, he, by rw [qo (V.trans an).le]; exact V.le,
            by rw [qf (V.trans an).le]; exact an.le⟩, qf (V.trans an).le]
        rw [aQ, F]; exact hv.trans_le ((ql _ _).trans (half_le_self H.le))
      · let mid := (a.1 + b.1) / 2
        have i : a.1 < mid ∧ mid < b.1 := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
        have al : mid ∈ qd (0 : qa) 1 := ⟨a.2.1.trans i.1.le, i.2.le.trans b.2.2⟩
        have ax : mid ∉ E := fun h => a1 ⟨mid, h, i.1, i.2⟩
        obtain ⟨n, y, S, a4, ah, T, A⟩ := zt j R Q al ax
        let L := qM E mid; let N := qS E mid
        have a2 : L ≤ a.1 := q9 fun h => a1 ⟨L, n, h, a4.trans i.2⟩
        have X : b.1 ≤ N := q9 fun h => a1 ⟨N, y, i.1.trans ah, h⟩
        have f : L < N := a4.trans ah
        have F := zB j R Q d n y S T f A
          ⟨a2, i.1.le.trans ah.le⟩ ⟨a4.le.trans i.2.le, X⟩
        obtain ⟨g, t, a8⟩ := vR.mp
          ((C (d L) L N f).continuousAt (x := (a, b))) P H
        let k := min (min (P / 2) ((b.1 - a.1) / 3)) g
        have Z : 0 < k := vA (vA (x4 H) (by linarith)) t
        let δL := if L < a.1 then min k (a.1 - L) else k
        let m := if b.1 < N then min δL (N - b.1) else δL
        have ap : 0 < δL := by dsimp [δL]; split_ifs with h <;> [exact vA Z (zH.mpr h); exact Z]
        have W : 0 < m := by dsimp [m]; split_ifs with h <;> [exact vA ap (zH.mpr h); exact ap]
        have G : m ≤ δL := by dsimp [m]; split_ifs <;> [exact ql _ _; exact qE _]
        have a5 : δL ≤ k := by dsimp [δL]; split_ifs <;> [exact ql _ _; exact qE _]
        have Y : m ≤ k := G.trans a5
        refine ⟨m, W, fun u v hu hv => ?_⟩
        have af := hu.trans_le Y; have a3 := hv.trans_le Y
        have o : u.1 < v.1 := by
          have : k ≤ (b.1 - a.1) / 3 := (ql _ _).trans (qR _ _)
          linarith [(jr.mp af).2, (jr.mp a3).1]
        by_cases I : L ≤ u.1 ∧ v.1 ≤ N
        · have ak := zB j R Q d n y S T f A
            ⟨I.1, o.le.trans I.2⟩ ⟨I.1.trans o.le, I.2⟩
          rw [ak, F]
          have hd : dist (u, v) (a, b) < g :=
            max_lt (af.trans_le (qR _ _)) (a3.trans_le (qR _ _))
          simpa [Real.dist_eq] using a8 hd
        · have ae : ∃ e ∈ E, u.1 ≤ e ∧ e ≤ v.1 := by
            by_cases a0 : u.1 < L
            · have ad : a.1 = L := qZ (q9 fun O => by
                have : m ≤ a.1 - L := G.trans (by simp [δL, O])
                linarith [(jr.mp hu).1]) a2
              have aO : L ≤ v.1 := by
                have : k ≤ (b.1 - a.1) / 3 := (ql _ _).trans (qR _ _)
                linarith [(jr.mp a3).1, ad]
              exact ⟨L, n, a0.le, aO⟩
            · have ao : N < v.1 := qH fun h => I ⟨q9 a0, h⟩
              have ag : b.1 = N := qZ X (q9 fun O => by
                have : m ≤ N - b.1 := by simp [m, O]
                linarith [(jr.mp hv).2])
              have aG : u.1 ≤ N := by
                have : k ≤ (b.1 - a.1) / 3 := (ql _ _).trans (qR _ _)
                linarith [(jr.mp af).2, ag]
              exact ⟨N, y, aG, ao.le⟩
          have aa : qQ E d u.1 v.1 = v.1 := by
            obtain ⟨e, he, aS, aT⟩ := ae
            dsimp [qQ]; rw [qO ⟨e, he, by rwa [qo o.le],
              by rwa [qf o.le]⟩, qf o.le]
          have ai : qQ E d a.1 b.1 = b.1 := by
            by_cases a0 : u.1 < L
            · have ad : a.1 = L := qZ (q9 fun O => by
                have : m ≤ a.1 - L := G.trans (by simp [δL, O])
                linarith [(jr.mp hu).1]) a2
              rw [F, ad, jR _ f X]
            · have ao : N < v.1 := qH fun h => I ⟨q9 a0, h⟩
              have ag : b.1 = N := qZ X (q9 fun O => by
                have : m ≤ N - b.1 := by simp [m, O]
                linarith [(jr.mp hv).2])
              rw [F, ag, jS, j4 _ f a2]
          rw [aa, ai]
          exact a3.trans_le (((ql _ _).trans (ql _ _)).trans (half_le_self H.le))
    rcases vC c.1 K.1 with O | aN | aJ
    · obtain ⟨m, W, hf⟩ := J c K O
      exact vc.mpr ⟨m, W, fun ⟨u, v⟩ hd => hf u v
        ((qp _ _).trans_lt hd) ((zT _ _).trans_lt hd)⟩
    · cases (qb aN.symm : K = c)
      by_cases a7 : c.1 ∈ E
      · have F : qQ E d c.1 c.1 = c.1 := by
          dsimp [qQ]; rw [qO ⟨c.1, a7, by simp, by simp⟩, vQ]
        obtain ⟨δR, hδR, hRprop⟩ : ∃ δR > 0, ∀ u v : qI,
            c.1 ≤ u.1 → u.1 < c.1 + δR → c.1 ≤ v.1 → v.1 < c.1 + δR →
            |qQ E d u.1 v.1 - c.1| < P := by
          by_cases a9 : ∃ e ∈ E, c.1 < e ∧ e < c.1 + P / 2
          · obtain ⟨e, he, aR, aW⟩ := a9
            refine ⟨e - c.1, zH.mpr aR, fun u v aj af ay a3 => ?_⟩
            have V : u.1 < e := by linarith
            have aK : v.1 < e := by linarith
            have aC : c.1 ≤ qQ E d u.1 v.1 :=
              aj.trans ((qp _ _).trans (vb j R Q d u.2 v.2).1)
            have aP : qQ E d u.1 v.1 ≤ e := by
              dsimp [qQ]; split_ifs with r
              · exact (max_lt V aK).le
              · have aw : u.1 ∉ E := fun h => r ⟨u.1, h, ql _ _, qp _ _⟩
                obtain ⟨n, y, _, M, D, _, _⟩ := zt j R Q u.2 aw
                have au : qM E u.1 < v.1 := qH fun h =>
                  r ⟨_, n, by rwa [qh (h.trans M.le)], M.le.trans (qp _ _)⟩
                have ab : v.1 < qS E u.1 := qH fun h =>
                  r ⟨_, y, (ql _ _).trans D.le, by rwa [qf (D.le.trans h)]⟩
                have aL : qS E u.1 ≤ e := by
                  rcases qv e 1 with aA | aA
                  · exact csInf_le ⟨u.1, fun _ h => h.2.1⟩ ⟨he, V.le, aA⟩
                  · exact (csInf_le (s := E ∩ qd u.1 1) ⟨u.1, fun _ h => h.2.1⟩ ⟨Q, u.2.2, qE
                      1⟩).trans aA
                exact (x6 _ (M.trans D) ⟨M.le, D.le⟩
                  ⟨au.le, ab.le⟩).2.trans aL
            rw [zi (zo.mpr aC)]; linarith
          · by_cases aF : c.1 = 1
            · refine ⟨1, vt, fun u v aj _ ay _ => ?_⟩
              have hu : u.1 = 1 := qZ u.2.2 (by linarith)
              have hv : v.1 = 1 := qZ v.2.2 (by linarith)
              rw [hu, hv, aF, show qQ E d 1 1 = 1 from by
                dsimp [qQ]; rw [qO ⟨1, Q, by simp, by simp⟩, vQ]]
              simp [H]
            · have aq : c.1 < 1 := qy c.2.2 aF
              let w := min 1 (c.1 + P / 4)
              have aY : c.1 < w := vA aq (by linarith)
              let m' := (c.1 + w) / 2
              have l : c.1 < m' ∧ m' < c.1 + P / 2 :=
                ⟨by dsimp [m']; linarith, by dsimp [m']; linarith [qR 1 (c.1 + P / 4)]⟩
              have ar : m' ∈ qd (0 : qa) 1 :=
                ⟨c.2.1.trans l.1.le, by dsimp [m']; linarith [ql 1 (c.1 + P / 4)]⟩
              have aH : m' ∉ E := fun h => a9 ⟨m', h, l.1, l.2⟩
              obtain ⟨n, y, S, a4, ah, T, A⟩ := zt j R Q ar aH
              have a6 : qM E m' = c.1 := qZ
                (q9 fun h => a9 ⟨_, n, h, a4.trans l.2⟩)
                (kG ⟨m', fun _ h => h.2.2⟩ ⟨a7, c.2.1, l.1.le⟩)
              rw [a6] at n S a4 A
              have f : c.1 < qS E m' := l.1.trans ah
              obtain ⟨g, t, a8⟩ := vR.mp
                ((C (d c.1) c.1 (qS E m') f).continuousAt
                  (x := (c, c))) P H
              refine ⟨min g (qS E m' - c.1), vA t (zH.mpr f),
                fun u v aj af ay a3 => ?_⟩
              have D : u.1 ≤ qS E m' := by linarith [qR g (qS E m' - c.1)]
              have ab : v.1 ≤ qS E m' := by linarith [qR g (qS E m' - c.1)]
              rw [zB j R Q d a7 y c.2.1 T f A
                ⟨aj, D⟩ ⟨ay, ab⟩]
              have hd : dist (u, v) (c, c) < g := max_lt
                (by change |u.1 - c.1| < g; rw [zi (by linarith)]
                    linarith [ql g (qS E m' - c.1)])
                (by change |v.1 - c.1| < g; rw [zi (by linarith)]
                    linarith [ql g (qS E m' - c.1)])
              have aM := jR (d c.1) f f.le
              simpa [Real.dist_eq, aM] using a8 hd
        let m := min (P / 2) δR
        refine vc.mpr ⟨m, vA (x4 H) hδR, fun ⟨u, v⟩ hd => ?_⟩
        change |qQ E d u.1 v.1 - qQ E d c.1 c.1| < P
        rw [F]
        have hu : |u.1 - c.1| < m := (qp _ _).trans_lt hd
        have hv : |v.1 - c.1| < m := (zT _ _).trans_lt hd
        by_cases U : c.1 ≤ u.1 ∧ c.1 ≤ v.1
        · exact hRprop u v U.1 (by linarith [(jr.mp hu).2, qR (P / 2) δR])
            U.2 (by linarith [(jr.mp hv).2, qR (P / 2) δR])
        · by_cases B : u.1 ≤ c.1 ∧ v.1 ≤ c.1
          · have aC : max u.1 v.1 ≤ qQ E d u.1 v.1 :=
              (vb j R Q d u.2 v.2).1
            have aP : qQ E d u.1 v.1 ≤ c.1 := by
              dsimp [qQ]; split_ifs with r
              · exact q4 B.1 B.2
              · have aw : u.1 ∉ E := fun h => r ⟨u.1, h, ql _ _, qp _ _⟩
                obtain ⟨n, y, _, M, D, _, _⟩ := zt j R Q u.2 aw
                have au : qM E u.1 < v.1 := qH fun h =>
                  r ⟨_, n, by rwa [qh (h.trans M.le)], M.le.trans (qp _ _)⟩
                have ab : v.1 < qS E u.1 := qH fun h =>
                  r ⟨_, y, (ql _ _).trans D.le, by rwa [qf (D.le.trans h)]⟩
                have aI : qS E u.1 ≤ c.1 :=
                  csInf_le ⟨u.1, fun _ h => h.2.1⟩ ⟨a7, B.1, c.2.2⟩
                exact (x6 _ (M.trans D) ⟨M.le, D.le⟩
                  ⟨au.le, ab.le⟩).2.trans aI
            rw [jr]; constructor
            · linarith [(jr.mp hu).1, qp u.1 v.1, ql (P / 2) δR]
            · linarith [H]
          · have r : ∃ e ∈ E, min u.1 v.1 ≤ e ∧ e ≤ max u.1 v.1 :=
              ⟨c.1, a7, by
                by_cases ac : c.1 ≤ u.1
                · exact qX (q9 fun az => U ⟨ac, az.le⟩)
                · exact qu ((qH ac).le),
               by
                by_cases ac : u.1 ≤ c.1
                · exact k3 (q9 fun az => B ⟨ac, az.le⟩)
                · exact z4 ((qH ac).le)⟩
            have aD : qQ E d u.1 v.1 = max u.1 v.1 := qO r
            rw [aD]
            rcases qv u.1 v.1 with h | h
            · rw [qf h]; exact hv.trans_le ((ql _ _).trans (by linarith))
            · rw [qm h]; exact hu.trans_le ((ql _ _).trans (by linarith))
      · obtain ⟨n, y, S, a6, am, T, A⟩ := zt j R Q c.2 a7
        have f : qM E c.1 < qS E c.1 := a6.trans am
        obtain ⟨g, t, a8⟩ := vR.mp
          ((C (d (qM E c.1)) (qM E c.1) (qS E c.1)
            f).continuousAt (x := (c, c))) P H
        let m := min g (min (c.1 - qM E c.1) (qS E c.1 - c.1))
        refine vc.mpr
          ⟨m, vA t (vA (zH.mpr a6) (zH.mpr am)), fun ⟨u, v⟩ hd => ?_⟩
        have hu : |u.1 - c.1| < m := (qp _ _).trans_lt hd
        have hv : |v.1 - c.1| < m := (zT _ _).trans_lt hd
        have aU : m ≤ c.1 - qM E c.1 := (qR _ _).trans (ql _ _)
        have aX : m ≤ qS E c.1 - c.1 := (qR _ _).trans (qR _ _)
        change dist (qQ E d u.1 v.1) (qQ E d c.1 c.1) < P
        rw [zB j R Q d n y S T f A
              ⟨by linarith [(jr.mp hu).1], by linarith [(jr.mp hu).2]⟩
              ⟨by linarith [(jr.mp hv).1], by linarith [(jr.mp hv).2]⟩,
            zB j R Q d n y S T f A
              ⟨a6.le, am.le⟩ ⟨a6.le, am.le⟩]
        simpa [Real.dist_eq] using a8 (hd.trans_le (ql _ _))
    · obtain ⟨m, W, hf⟩ := J K c aJ
      refine vc.mpr ⟨m, W, fun ⟨u, v⟩ hd => ?_⟩
      change |qQ E d u.1 v.1 - qQ E d c.1 K.1| < P
      rw [kb j R Q d u.2 v.2, kb j R Q d c.2 K.2]
      exact hf v u ((zT _ _).trans_lt hd) ((qp _ _).trans_lt hd)
private theorem vv {E : Set qa} (H : E ⊆ qd (0 : qa) 1) (i : zI E)
    (v : (0 : qa) ∈ E) (o : (1 : qa) ∈ E) (d : qa → Bool) :
    let m := ja i v o d
    qK m i0 ∧ zD m ∧ qA m i1 ∧
    q0 m = E ∧
    (∀ L K : qa, L ∈ E → K ∈ E → L < K → (∀ r ∈ vF L K, r ∉ E) →
      ((∃ x : qI, L < x.1 ∧ x.1 < K ∧ (m (x, x)).1 = K) ↔ d L = true)) := by
 intro m;have j:zD m:=fun x y=> qb (kb i v o d x.2 y.2)
 have ar : ∀x:qI,m (i0,x)=x∧m (x,i0)=x:=fun x=>by
  have hL:m (i0,x)=x:=qb (by
   change qQ E d 0 x.1=x.1
   dsimp[qQ];rw[qO ⟨0,v,by simp[x.2.1],by simp[x.2.1]⟩,qf x.2.1])
  exact⟨hL,(j x i0).trans hL⟩
 have aA:qA m i1:=fun x=>by
  have hL:m (i1,x)=i1:=qb (by
   change qQ E d 1 x.1=1
   dsimp[qQ];rw[qO ⟨1,o,by simp[x.2.2],by simp[x.2.2]⟩,qm x.2.2])
  exact⟨hL,(j x i1).trans hL⟩
 have X : ∀x y₁ y₂:qa,x∈qd (0:qa) 1→y₁∈qd (0:qa) 1 →
  y₂∈qd (0:qa) 1→y₁≤y₂→qQ E d x y₁≤qQ E d x y₂:=by
  intro x y₁ y₂ hx aF a3 hy;by_cases J : ∃e∈E,min x y₁≤e∧e≤max x y₁
  · rw[show qQ E d x y₁=max x y₁ from qO J];exact(jp x hy).trans (vb i v o d hx a3).1
  · have aq:x∉E:=fun h=>J ⟨x,h,ql _ _,qp _ _⟩
    obtain⟨l,n,p,s,t,q,k⟩:=zt i v o hx aq
    have I:qM E x<y₁:=qH fun h=> J ⟨_,l,by rwa[qh (h.trans s.le)],s.le.trans (qp _ _)⟩
    have P:y₁<qS E x:=qH fun h=> J ⟨_,n,(ql _ _).trans t.le,by rwa[qf (t.le.trans h)]⟩
    rw[zB i v o d l n p q (s.trans t) k ⟨s.le,t.le⟩ ⟨I.le,P.le⟩];by_cases O:y₂≤qS E x
    · rw[zB i v o d l n p q (s.trans t) k ⟨s.le,t.le⟩ ⟨I.le.trans hy,O⟩]
      dsimp[z0];split_ifs
      · exact xQ _ (by linarith)
      · have hd:0<qS E x-qM E x:=zH.mpr (s.trans t)
        have:(qM E x+(x-qM E x)+(y₂-qM E x) - (x-qM E x)*(y₂-qM E x)/(qS E x-qM E x)) -
         (qM E x+(x-qM E x)+(y₁-qM E x) - (x-qM E x)*(y₁-qM E x)/(qS E x-qM E x)) =
         (y₂-y₁)*(qS E x-x)/(qS E x-qM E x):=by
         field_simp;ring
        linarith [qV (zk (zo.mpr hy) (zo.mpr t.le)) hd.le]
    · exact(x6 _ (s.trans t) ⟨s.le,t.le⟩ ⟨I.le,P.le⟩).2.trans ((q9 fun h=>O h.le).trans
       ((zT x y₂).trans (vb i v o d hx a3).1))
 have G : ∀e x:qa,e∈E→x∈qd (0:qa) 1 →
  qQ E d e x=max e x:=fun e x he _=>by
  dsimp[qQ];rw[qO ⟨e,he,ql _ _,qp _ _⟩]
 have hassoc_ord : ∀x y z:qI,x.1≤y.1→y.1≤z.1 →qQ E d (qQ E d x.1 y.1) z.1 =
  qQ E d x.1 (qQ E d y.1 z.1):=fun x y z w A=>by
  let f:=qQ E d;have M : ∀e∈E,x.1≤e→e≤z.1→f (f x.1 y.1) z.1=f x.1 (f y.1 z.1):=by
   intro e he a2 a9;rcases qv y.1 e with aI|aJ
   · have B:f x.1 y.1≤e:=by
      have:=X x.1 y.1 e x.2 y.2 (H he) aI;rwa[kb i v o d x.2 (H he),G e x.1 he x.2,qm a2] at this
     have aj:f y.1 z.1=z.1:=by
      dsimp[f,qQ];rw[qO ⟨e,he,by rwa[qo A],
       by rwa[qf A]⟩,qf A]
     have hL:f (f x.1 y.1) z.1=z.1:=by
      exact(qO ⟨e,he,by rw[qo (B.trans a9)];exact B,
       by rw[qf (B.trans a9)];exact a9⟩).trans (qf (B.trans a9))
     have hR:f x.1 z.1=z.1:=by
      dsimp[f,qQ];rw[qO ⟨e,he,by rwa[qo (w.trans A)],
       by rwa[qf (w.trans A)]⟩,qf (w.trans A)]
     rw[hL,aj,hR]
   · have a4:f x.1 y.1=y.1:=by
      dsimp[f,qQ];rw[qO ⟨e,he,by rwa[qo w],
       by rwa[qf w]⟩,qf w]
     have F:e ≤ f y.1 z.1:=aJ.trans ((qp _ _).trans (vb i v o d y.2 z.2).1)
     have hR:f x.1 (f y.1 z.1)=f y.1 z.1:=by
      exact(qO ⟨e,he,by rw[qo (a2.trans F)];exact a2,
       by rw[qf (a2.trans F)];exact F⟩).trans
       (qf (a2.trans F))
     rw[a4,hR]
  by_cases u : ∃e∈E,x.1≤e∧e≤z.1
  · obtain⟨e,he,a6,aa⟩:=u;exact M e he a6 aa
  · have aq:x.1∉E:=fun h=>u ⟨x.1,h,qE _,w.trans A⟩
    obtain⟨l,n,p,s,t,q,k⟩:=zt i v o x.2 aq;have av:z.1<qS E x.1:=qH fun h=>u ⟨_,n,t.le,h⟩
    have g:qM E x.1<qS E x.1:=s.trans t;have R:x.1∈qd (qM E x.1) (qS E x.1):=⟨s.le,t.le⟩
    have Q:y.1∈qd (qM E x.1) (qS E x.1):=⟨s.le.trans w,A.trans av.le⟩
    have ae:z.1∈qd (qM E x.1) (qS E x.1):=⟨s.le.trans (w.trans A),av.le⟩
    have T:=x6 (d (qM E x.1)) g R Q;have W:=x6 (d (qM E x.1)) g Q ae
    change f (f x.1 y.1) z.1=f x.1 (f y.1 z.1)
    simp only[f,zB i v o d l n p q g k R Q,zB i v o d l n p q g k Q ae]
    rw[zB i v o d l n p q g k ⟨R.1.trans ((qp _ _).trans T.1),T.2⟩ ae,zB i v o d l n p q g k R
     ⟨Q.1.trans ((qp _ _).trans W.1),W.2⟩]
    exact kx _ g R ae
 have hassoc : ∀x y z:qI,m (m (x,y),z)=m (x,m (y,z)):=by
  have ho : ∀a b c:qI,a.1≤b.1→b.1≤c.1→m (m (a,b),c)=m (a,m (b,c)):=
   fun a b c o h2=>qb (hassoc_ord a b c o h2)
  have ak : ∀a b c:qI,c.1≤b.1→b.1≤a.1→m (m (a,b),c)=m (a,m (b,c)):=
   fun a b c o h2=>by
    rw[j (m (a,b)) c,j a b,←ho c b a o h2,j (m (c,b)) a,j c b]
  have N : ∀a b c:qI,a.1≤b.1 → c.1≤b.1→m (m (a,b),c)=m (a,m (b,c)):=by
   intro a b c V ab;by_cases u : ∃e∈E,min a.1 c.1≤e∧e≤b.1
   · obtain⟨e,he,a6,aa⟩:=u
     by_cases Z:a.1≤e
     · have a5:m (a,b)=b:=qb (by
        change qQ E d a.1 b.1=b.1
        dsimp[qQ];rw[qO ⟨e,he,by rwa[qo V],
         by rwa[qf V]⟩,qf V])
       have C:e≤(m (b,c)).1:=aa.trans ((qp _ _).trans (vb i v o d b.2 c.2).1)
       have an:m (a,m (b,c))=m (b,c):=qb (by
        change qQ E d a.1 (m (b,c)).1=(m (b,c)).1
        dsimp[qQ];rw[qO ⟨e,he,by rw[qo (Z.trans C)];exact Z,
         by rw[qf (Z.trans C)];exact C⟩,
         qf (Z.trans C)])
       rw[a5,an]
     · have a7:c.1≤e:=by
        rcases min_cases a.1 c.1 with ⟨hm,_⟩|⟨hm,_⟩
        · exact False.elim (Z (hm▸a6))
        · rwa[hm] at a6
       have ai:m (b,c)=b:=qb (by
        change qQ E d b.1 c.1=b.1
        dsimp[qQ];rw[qO ⟨e,he,by rwa[qh ab],
         by rwa[qm ab]⟩,qm ab])
       have D:e≤(m (a,b)).1:=aa.trans ((zT _ _).trans (vb i v o d a.2 b.2).1)
       have ao:m (m (a,b),c)=m (a,b):=qb (by
        change qQ E d (m (a,b)).1 c.1=(m (a,b)).1
        dsimp[qQ];rw[qO ⟨e,he,by rw[qh (a7.trans D)];exact a7,
         by rw[qm (a7.trans D)];exact D⟩,
         qm (a7.trans D)])
       rw[ai,ao]
   · have aG:b.1∉E:=fun h=>u ⟨b.1,h,qu V,qE _⟩
     obtain⟨l,n,p,ag,a8,q,k⟩:=zt i v o b.2 aG;have aH:qM E b.1<a.1:=qH fun h=> u ⟨_,l,qu h,ag.le⟩
     have aK:qM E b.1<c.1:=qH fun h=> u ⟨_,l,qX h,ag.le⟩;have g:=ag.trans a8
     have a0:a.1∈qd (qM E b.1) (qS E b.1):=⟨aH.le,V.trans a8.le⟩
     have Y:b.1∈qd (qM E b.1) (qS E b.1):=⟨ag.le,a8.le⟩
     have ad:c.1∈qd (qM E b.1) (qS E b.1):=⟨aK.le,ab.trans a8.le⟩;have T:=x6 (d (qM E b.1)) g a0 Y
     have W:=x6 (d (qM E b.1)) g Y ad;apply qb
     change qQ E d (qQ E d a.1 b.1) c.1 =qQ E d a.1 (qQ E d b.1 c.1)
     rw[zB i v o d l n p q g k a0 Y,zB i v o d l n p q g k Y ad,zB i v o d l n p q g k
      ⟨a0.1.trans ((qp _ _).trans T.1),T.2⟩ ad,
      zB i v o d l n p q g k a0 ⟨Y.1.trans ((qp _ _).trans W.1),W.2⟩]
     exact kx _ g a0 ad
  have aC : ∀a b c:qI,b.1≤a.1→b.1≤c.1→m (m (a,b),c)=m (a,m (b,c)):=by
   intro a b c ax aE;rcases qv a.1 c.1 with ay|aD
   · rw[j a b,ho b a c ax ay,j a c,←N b c a aE ay,j (m (b,c)) a]
   · rw[j b c,←ak a c b aE aD,j a c,N c a b aD ax,j c (m (a,b))]
  intro x y z;rcases qv x.1 y.1 with w|aB<;>rcases qv y.1 z.1 with A|aw
  · exact ho x y z w A
  · exact N x y z w aw
  · exact aC x y z aB A
  · exact ak x y z aw aB
 have ap:q0 m=E:=by
  ext r;constructor
  · intro hr
    by_contra ac
    obtain⟨l,n,p,ah,af,q,k⟩:=zt i v o hr.1 ac;have U:qQ E d r r=r:=by
     have:=qq qn hr.2;simpa[m,ja,qr hr.1] using this
    rw[zB i v o d l n p q (ah.trans af) k ⟨ah.le,af.le⟩ ⟨ah.le,af.le⟩] at U
    dsimp[z0] at U;split_ifs at U
    · rcases qv (qS E r) (r+r-qM E r) with h|h
      · rw[qo h] at U;linarith
      · rw[qh h] at U;linarith
    · have hd:0<qS E r-qM E r:=zH.mpr (ah.trans af)
      have:(r-qM E r)*(r-qM E r)/(qS E r-qM E r) =
       r-qM E r:=by linarith
      rw[div_eq_iff hd.ne'] at this;nlinarith
  · intro ac
    have S:=H ac;refine⟨S,qb ?_⟩
    simp only[m,ja,ContinuousMap.coe_mk,qr S];rw[G r r ac S,vQ]
 refine⟨⟨hassoc,ar⟩,j,aA,ap,fun L K hα hβ g k=> ?_⟩
 have al:=(H hα).1;have am:=(H hβ).2;cases hb:d L
 · simp only[Bool.false_eq_true,iff_false];rintro⟨x,au,az,a1⟩
   change qQ E d x.1 x.1=K at a1;rw[zB i v o d hα hβ al am g k ⟨au.le,az.le⟩ ⟨au.le,az.le⟩,hb] at a1
   dsimp[z0] at a1;have hd:0<K-L:=zH.mpr g
   have:K-(L+(x.1-L)+(x.1-L)-(x.1-L)*(x.1-L)/(K-L)) =
    (K-x.1)*(K-x.1)/(K-L):=by field_simp;ring
   have aL:0<(K-x.1)*(K-x.1)/(K-L):=by positivity
   linarith
 · simp only[iff_true]
   let mid:qI:=⟨(L+K)/2,by linarith,by linarith⟩
   refine⟨mid,by dsimp[mid];linarith,by dsimp[mid];linarith,?_⟩
   change qQ E d mid.1 mid.1=K
   rw[zB i v o d hα hβ al am g k
    ⟨by dsimp[mid];linarith,by dsimp[mid];linarith⟩
    ⟨by dsimp[mid];linarith,by dsimp[mid];linarith⟩,hb]
   dsimp[z0,mid];exact qo (by linarith)
private theorem zR {φ : qI ≃ₜ qI} (k : φ i0 = i0) (_ : φ i1 = i1) :
 zV (fun x : qI => (φ x : qa)) := by
 intro x y a;have f:x.1<y.1:=qF.mpr a;by_contra j
 have d:(φ y:qa)<(φ x:qa):=qy (q9 j) fun h=>a.ne (φ.injective (qb h.symm))
 have g:zd (fun t:qa=>(φ (qg t):qa)) (qd 0 x.1):=(qc.comp (φ.continuous.comp qU)).continuousOn
 obtain⟨t,b,c⟩:=zw x.2.1 g
  ⟨by change (φ (qg 0)).1≤(φ y).1;rw[qr ⟨qE 0,qx⟩];change (φ i0).1≤(φ y).1
      rw[k];exact(φ y).2.1,
      by rw[zu x];exact d.le⟩
 have i:(⟨t,b.1,b.2.trans x.2.2⟩:qI)=y:=φ.injective (qb (by
  dsimp only at c;rwa[qr ⟨b.1,b.2.trans x.2.2⟩] at c))
 exact(b.2.trans_lt f).ne (qq qn i)
private theorem kv {φ : qI ≃ₜ qI} (b : φ i0 = i1) (d : φ i1 = i0) :
 StrictAnti (fun x : qI => (φ x : qa)) := by
 have c:=zR (φ:=φ.trans qL)
  (by simp[b,xS]) (by simp[d,xR])
 intro x y a;have h:=c a;simp only[Homeomorph.trans_apply,xl] at h;linarith
private theorem vY {c t : zY 0 1} (N : qK c i0) (O : qA c i1) (Y : qK t i0) (a0 : qA t i1) :
 (∃ φ : qI ≃ₜ qI, qk φ c = t) ↔ ∃ φ : qI ≃ₜ qI, zV (fun x : qI => (φ x : qa)) ∧
 φ i0 = i0 ∧ φ i1 = i1 ∧ (∀ x : qI, c (x, x) = x ↔ t (φ x, φ x) = φ x) ∧
 (∀ p n : qI, p.1 < n.1 → c (p, p) = p → c (n, n) = n →
 (∀ x : qI, p.1 < x.1 → x.1 < n.1 → c (x, x) ≠ x) →
 ((∃ x : qI, p.1 < x.1 ∧ x.1 < n.1 ∧ c (x, x) = n) ↔
 (∃ y : qI, (φ p).1 < y.1 ∧ y.1 < (φ n).1 ∧ t (y, y) = φ n))) := by
 constructor
 · rintro⟨φ,rfl⟩
   have h0:φ i0=i0:=zQ (qG φ N) Y;have h1:φ i1=i1:=vx (zj φ O) a0;have l:=zR h0 h1
   have ag : ∀x y:qI,qk φ c (φ x,φ y)=φ (c (x,y)):=fun x y=>by
    simp[qk]
   refine⟨φ,l,h0,h1,fun x=>⟨fun hx=>by rw[ag,hx],fun hx=>φ.injective (by rwa[←ag])⟩,
    fun p n _ _ _ _=>⟨?_,?_⟩⟩
   · rintro⟨x,T,a1,aa⟩
     exact⟨φ x,l (qF.mp T),l (qF.mp a1),
      by rw[ag,aa]⟩
   · rintro⟨y,T,a1,a9⟩
     let x:=φ.symm y;have a6:φ x=y:=φ.apply_symm_apply y;have aE:p.1<x.1:=by
      by_contra bk
      rcases q3 (q9 bk) with M|R
      · exact T.ne (by rw[←a6,qb M])
      · exact T.not_gt (by rw[←a6];exact l (qF.mp R))
     have ah:x.1<n.1:=by
      by_contra ac
      rcases q3 (q9 ac) with M|R
      · exact a1.ne (by rw[←a6,qb M])
      · exact a1.not_gt (by rw[←a6];exact l (qF.mp R))
     exact⟨x,aE,ah,φ.injective (by rw[←ag,a6,a9])⟩
 · rintro⟨φ,l,h0,h1,a7,ar⟩
   have a3:zV (fun y:qI=>(φ.symm y:qa)):=fun y₁ y₂ hy=>by
    by_contra ac
    rcases q3 (q9 ac) with M|R
    · exact hy.ne (by
       have:φ.symm y₁=φ.symm y₂:=qb M.symm
       simpa using qq φ this)
    · have h:=l (qF.mp R)
      simp only[Homeomorph.apply_symm_apply] at h;exact(qF.mpr hy).not_gt h
   have J:(0:qa)∈q0 c:=q5.mpr (N.2 i0).1;have I:(1:qa)∈q0 c:=q5.mpr (O i1).1
   have bl:(0:qa)∈q0 t:=q5.mpr (Y.2 i0).1;have bm:(1:qa)∈q0 t:=q5.mpr (a0 i1).1
   have Q : ∀(p n:qa) (C:p∈q0 c) (D:n∈q0 c) (d:p<n),(∀r∈vF p n,r∉q0 c) →
    let αI:qI:=⟨p,C.1⟩;let βI:qI:=⟨n,D.1⟩
    ∃L:qd p n≃ₜqd (φ αI).1 (φ βI).1,zV (fun u:qd p n=>(L u:qa)) ∧(L ⟨p,qE p,d.le⟩:qa)=(φ αI).1 ∧
     (L ⟨n,d.le,qE n⟩:qa)=(φ βI).1 ∧
     ∀u v:qd p n,t (⟨(L u).1,(φ αI).2.1.trans (L u).2.1,(L u).2.2.trans (φ βI).2.2⟩,
      ⟨(L v).1,(φ αI).2.1.trans (L v).2.1,(L v).2.2.trans (φ βI).2.2⟩) =
      ⟨(L (z6 N O C D d (u,v))).1,(φ αI).2.1.trans (L _).2.1,(L _).2.2.trans (φ βI).2.2⟩:=by
    intro p n C D d B αI βI;have b5:(φ αI).1∈q0 t:=q5.mpr ((a7 αI).mp (q5.mp C))
    have b1:(φ βI).1∈q0 t:=q5.mpr ((a7 βI).mp (q5.mp D));have ao:(φ αI).1<(φ βI).1:=l (qF.mp d)
    have aC : ∀s∈vF (φ αI).1 (φ βI).1,s∉q0 t:=fun s hs aY=>by
     let y:qI:=⟨s,aY.1⟩;let x:=φ.symm y;have aE:p<x.1:=by
      simpa[x,αI] using a3 (qF.mp hs.1:φ αI<y)
     have ah:x.1<n:=by
      simpa[x,βI] using a3 (qF.mp hs.2:y < φ βI)
     have b4:c (x,x)=x:=(a7 x).mpr (by
      rw[φ.apply_symm_apply];exact q5.mp aY)
     exact B x.1 ⟨aE,ah⟩ (q5.mpr b4)
    have b9 : ∀x:qI,p<x.1→x.1<n → c (x,x)≠x:=fun x T a1 hx=> B x.1 ⟨T,a1⟩ (q5.mpr hx)
    have ak:=ar αI βI d (q5.mp C) (q5.mp D) b9;rcases ju N O C D d B with
     ⟨aL,i,a4,S,a5,X⟩|⟨aN,i,a4,S,a5,X⟩ <;>
    rcases ju Y a0 b5 b1 ao aC with
     ⟨aH,ab,U,Z,W,V⟩|⟨aD,ab,U,Z,W,V⟩
    · let L:=i.symm.trans ab
      have a2:zV (fun u:qd p n=>(i.symm u:qa)):=fun H K hu=>by
       by_contra ac
       rcases q3 (q9 ac) with M|R
       · exact hu.ne (by simpa using qq i (qb M.symm))
       · have h:=a4 (qF.mp R)
         simp only[Homeomorph.apply_symm_apply] at h;exact(qF.mpr hu).not_gt h
      refine⟨L,fun H K hu=>U (qF.mp (a2 hu)),?_,?_,fun u v=> ?_⟩
      · have:i.symm ⟨p,qE p,d.le⟩=i0:=i.injective (by rw[i.apply_symm_apply];exact qb S.symm)
        simp[L,this,Z]
      · have:i.symm ⟨n,d.le,qE n⟩=i1:=i.injective (by rw[i.apply_symm_apply];exact qb a5.symm)
        simp[L,this,W]
      · apply qb
        have h2:=qq (fun op=>(op (L u,L v):qa)) V.symm
        have h1:=qq (fun op=>(i.symm (op (u,v)))) X.symm;simp only[z6,ContinuousMap.coe_mk] at h2 ⊢
        rw[h2];simp only[L,qk,ContinuousMap.coe_mk,Homeomorph.trans_apply,q1]
        dsimp only[qk,ContinuousMap.coe_mk] at h1;rw[i.symm_apply_apply] at h1;rw[←h1];rfl
    · exfalso
      obtain⟨y,aJ,aM,a9⟩:=aD;obtain⟨x,aF,aB,aa⟩:=ak.mpr ⟨y,aJ,aM,qb a9⟩
      exact(aL x aF aB).ne (qq qn aa)
    · exfalso
      obtain⟨x,aF,aB,aa⟩:=aN;obtain⟨y,aJ,aM,a9⟩:=ak.mp ⟨x,aF,aB,qb aa⟩
      exact(aH y aJ aM).ne (qq qn a9)
    · let L:=i.symm.trans ab
      have a2:zV (fun u:qd p n=>(i.symm u:qa)):=fun H K hu=>by
       by_contra ac
       rcases q3 (q9 ac) with M|R
       · exact hu.ne (by simpa using qq i (qb M.symm))
       · have h:=a4 (qF.mp R)
         simp only[Homeomorph.apply_symm_apply] at h;exact(qF.mpr hu).not_gt h
      refine⟨L,fun H K hu=>U (qF.mp (a2 hu)),?_,?_,fun u v=> ?_⟩
      · have:i.symm ⟨p,qE p,d.le⟩=i0:=i.injective (by rw[i.apply_symm_apply];exact qb S.symm)
        simp[L,this,Z]
      · have:i.symm ⟨n,d.le,qE n⟩=i1:=i.injective (by rw[i.apply_symm_apply];exact qb a5.symm)
        simp[L,this,W]
      · apply qb
        have h2:=qq (fun op=>(op (L u,L v):qa)) V.symm
        have h1:=qq (fun op=>(i.symm (op (u,v)))) X.symm;simp only[z6,ContinuousMap.coe_mk] at h2 ⊢
        rw[h2];simp only[L,qk,ContinuousMap.coe_mk,Homeomorph.trans_apply,q1]
        dsimp only[qk,ContinuousMap.coe_mk] at h1;rw[i.symm_apply_apply] at h1;rw[←h1];rfl
   let m (p n:qa) (C:p∈q0 c) (D:n∈q0 c) (d:p<n) (B : ∀r∈vF p n,r∉q0 c):=kd (Q p n C D d B)
   have P:=fun p n C D d B=> vd (Q p n C D d B)
   let _inst:DecidablePred (· ∈ q0 c):=Classical.decPred _
   let F (x:qI):qI:=if hx:x.1∈q0 c then φ x
    else
     let g:=zt (xu c) J I x.2 hx;let L:=m _ _ g.1 g.2.1 (g.2.2.2.1.trans g.2.2.2.2.1) g.2.2.2.2.2.2
     let w:=L ⟨x.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩
     ⟨w.1,(φ ⟨_,g.1.1⟩).2.1.trans w.2.1,w.2.2.trans (φ ⟨_,g.2.1.1⟩).2.2⟩
   have k : ∀(p n:qa) (C:p∈q0 c) (D:n∈q0 c) (d:p<n) (B : ∀r∈vF p n,r∉q0 c) (x:qI) (hx:x.1∈qd p n),
    (F x:qa)=(m p n C D d B ⟨x.1,hx⟩:qa):=by
    intro p n C D d B x hx;obtain⟨_,au,aw,_⟩:=P p n C D d B;by_cases G:x.1∈q0 c
    · have bh:x.1=p∨x.1=n:=by
       by_contra aR
       exact B x.1 ⟨qy hx.1 fun h=>aR (zA h.symm),qy hx.2 fun h=>aR (z1 h)⟩ G
      simp only[F,G,↓reduceDIte];rcases bh with M|M
      · have aS:x=⟨p,C.1⟩:=qb M
        have aV:(⟨x.1,hx⟩:qd p n)=⟨p,qE p,d.le⟩:=qb M;rw[aV,au,aS]
      · have b7:x=⟨n,D.1⟩:=qb M
        have aZ:(⟨x.1,hx⟩:qd p n)=⟨n,d.le,qE n⟩:=qb M;rw[aZ,aw,b7]
    · simp only[F,G,↓reduceDIte]
      have aT:x.1∈vF p n:=⟨qy hx.1 fun h=>G (h▸C),qy hx.2 fun h=>G (h.symm▸D)⟩
      obtain⟨hL,hR⟩:=vX (xu c) J I C D C.1.1 D.1.2 B aT
      have bc : ∀(a b:qa) (ha:a∈q0 c) (hb:b∈q0 c) (aU:a<b) (hg : ∀r∈vF a b,r∉q0 c)
       (b0:a≤x.1) (ah:x.1≤b),
       a=p→b=n →
       (m a b ha hb aU hg ⟨x.1,b0,ah⟩:qa) =
        (m p n C D d B ⟨x.1,hx⟩:qa):=by
       rintro a b ha hb aU hg b0 ah rfl rfl;rfl
      have o:=zt (xu c) J I x.2 G
      exact bc _ _ o.1 o.2.1 (o.2.2.2.1.trans o.2.2.2.2.1) o.2.2.2.2.2.2 o.2.2.2.1.le o.2.2.2.2.1.le
        hL hR
   have E : ∀x:qI,(hx:x.1∉q0 c) →
    let g:=zt (xu c) J I x.2 hx
    (φ ⟨_,g.1.1⟩).1<(F x).1∧(F x).1<(φ ⟨_,g.2.1.1⟩).1:=by
    intro x hx g;have d:=g.2.2.2.1.trans g.2.2.2.2.1
    obtain⟨ay,au,aw,_⟩:=P _ _ g.1 g.2.1 d g.2.2.2.2.2.2
    rw[k _ _ g.1 g.2.1 d g.2.2.2.2.2.2 x ⟨g.2.2.2.1.le,g.2.2.2.2.1.le⟩]
    have bo:=ay (a:=⟨_,qE _,d.le⟩) (b:=⟨x.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩) g.2.2.2.1
    have bp:=ay (a:=⟨x.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩) (b:=⟨_,d.le,qE _⟩) g.2.2.2.2.1
    exact⟨by linarith,by linarith⟩
   have A:zV F:=fun x y a6=>by
    have R:x.1<y.1:=qF.mpr a6;change (F x).1<(F y).1;by_cases G:x.1∈q0 c<;>by_cases ae:y.1∈q0 c
    · simp only[F,G,ae,↓reduceDIte];exact l a6
    · have g:=zt (xu c) J I y.2 ae
      have bf:x.1≤qM (q0 c) y.1:=kG ⟨y.1,fun _ h=>h.2.2⟩ ⟨G,x.2.1,R.le⟩
      have T:(F x).1≤(φ ⟨_,g.1.1⟩).1:=by
       simp only[F,G,↓reduceDIte];exact l.monotone (show x ≤ ⟨_,g.1.1⟩ from bf)
      exact T.trans_lt (E y ae).1
    · have g:=zt (xu c) J I x.2 G
      have be:qS (q0 c) x.1≤y.1:=csInf_le ⟨x.1,fun _ h=>h.2.1⟩ ⟨ae,R.le,y.2.2⟩
      have a1:(φ ⟨_,g.2.1.1⟩).1≤(F y).1:=by
       simp only[F,ae,↓reduceDIte];exact l.monotone (show ⟨_,g.2.1.1⟩≤y from be)
      exact(E x G).2.trans_le a1
    · have o:=zt (xu c) J I x.2 G
      by_cases b3:y.1<qS (q0 c) x.1
      · have d:=o.2.2.2.1.trans o.2.2.2.2.1
        have bb:=k _ _ o.1 o.2.1 d o.2.2.2.2.2.2 x ⟨o.2.2.2.1.le,o.2.2.2.2.1.le⟩
        have bj:=k _ _ o.1 o.2.1 d o.2.2.2.2.2.2 y ⟨o.2.2.2.1.le.trans R.le,b3.le⟩;rw[bb,bj]
        exact(P _ _ o.1 o.2.1 d o.2.2.2.2.2.2).1 (qF.mp R)
      · have bn:=zt (xu c) J I y.2 ae
        have bi:qS (q0 c) x.1≤qM (q0 c) y.1:=
         kG ⟨y.1,fun _ h=>h.2.2⟩ ⟨o.2.1,o.2.2.1.trans (o.2.2.2.1.trans o.2.2.2.2.1).le,q9 b3⟩
        exact(E x G).2.trans ((l.monotone (qP.mp bi)).trans_lt (E y ae).1)
   have ai:kT F:=fun y=>by
    let a8:=φ.symm y;by_cases G:a8.1∈q0 c
    · exact⟨a8,by simp[F,G,a8]⟩
    · have g:=zt (xu c) J I a8.2 G
      have d:=g.2.2.2.1.trans g.2.2.2.2.1;have bd:y.1∈qd (φ ⟨_,g.1.1⟩).1 (φ ⟨_,g.2.1.1⟩).1:=by
       have a6:y=φ a8:=(φ.apply_symm_apply y).symm;rw[a6]
       exact⟨(l (qF.mp g.2.2.2.1)).le,(l (qF.mp g.2.2.2.2.1)).le⟩
      let L:=m _ _ g.1 g.2.1 d g.2.2.2.2.2.2;let u:=L.symm ⟨y.1,bd⟩
      let x:qI:=⟨u.1,g.2.2.1.trans u.2.1,u.2.2.trans g.2.2.2.2.2.1⟩;refine⟨x,qb ?_⟩
      rw[k _ _ g.1 g.2.1 d g.2.2.2.2.2.2 x u.2];change (L u:qa)=y.1;simp[u]
   let Ψ:qI≃ₜqI:=(StrictMono.orderIsoOfSurjective F A ai).toHomeomorph
   have ba : ∀x,Ψ x=F x:=fun _=>rfl;refine⟨Ψ,?_⟩
   ext⟨y₁,y₂⟩
   obtain⟨f,rfl⟩ : ∃f,Ψ f=y₁:=⟨Ψ.symm y₁,Ψ.apply_symm_apply y₁⟩
   obtain⟨j,rfl⟩ : ∃j,Ψ j=y₂:=⟨Ψ.symm y₂,Ψ.apply_symm_apply y₂⟩
   have b8:(qk Ψ c) (Ψ f,Ψ j)=F (c (f,j)):=by
    change Ψ (c (Ψ.symm (Ψ f),Ψ.symm (Ψ j)))=_;rw[Ψ.symm_apply_apply,Ψ.symm_apply_apply];rfl
   rw[b8,ba,ba];by_cases af : ∃e∈q0 c,min f.1 j.1≤e∧e≤max f.1 j.1
   · obtain⟨e,he,T,a1⟩:=af
     let eI:qI:=⟨e,he.1⟩;have ad:c (eI,eI)=eI:=q5.mp he
     have bg:F eI=φ eI:=by simp[F,eI,he]
     have aj:t (F eI,F eI)=F eI:=bg▸(a7 eI).mp ad;rcases qv f.1 j.1 with am|aq
     · have az:f.1≤eI.1:=by rwa[qo am] at T
       have aA:eI.1≤j.1:=by rwa[qf am] at a1
       rw[(vg N O).2.2.2.2 eI f j ad (zA ⟨az,aA⟩),(vg Y a0).2.2.2.2 (F eI) (F f) (F j) aj
        (zA ⟨A.monotone (qP.mp az),A.monotone (qP.mp aA)⟩)]
       have aQ:(F f).1≤(F j).1:=A.monotone (qP.mp am);have aK:qW (f,j)=j:=qb (qf am)
       change (F (qW (f,j))).1=max (F f).1 (F j).1;rw[aK,qf aQ]
     · have ax:j.1≤eI.1:=by rwa[qh aq] at T
       have av:eI.1 ≤ f.1:=by rwa[qm aq] at a1
       rw[(vg N O).2.2.2.2 eI f j ad (z1 ⟨ax,av⟩),(vg Y a0).2.2.2.2 (F eI) (F f) (F j) aj
        (z1 ⟨A.monotone (qP.mp ax),A.monotone (qP.mp av)⟩)]
       have aO:(F j).1≤(F f).1:=A.monotone (qP.mp aq);have aK:qW (f,j)=f:=qb (qm aq)
       change (F (qW (f,j))).1=max (F f).1 (F j).1;rw[aK,qm aO]
   · have aX:f.1∉q0 c:=fun h=> af ⟨f.1,h,ql _ _,qp _ _⟩
     have g:=zt (xu c) J I f.2 aX
     have aP:qM (q0 c) f.1<j.1:=qH fun h=> af ⟨_,g.1,by rwa[qh (h.trans g.2.2.2.1.le)],
      g.2.2.2.1.le.trans (qp _ _)⟩
     have b2:j.1<qS (q0 c) f.1:=qH fun h=> af ⟨_,g.2.1,(ql _ _).trans g.2.2.2.2.1.le,
      by rwa[qf (g.2.2.2.2.1.le.trans h)]⟩
     have d:=g.2.2.2.1.trans g.2.2.2.2.1
     let H:qd (qM (q0 c) f.1) (qS (q0 c) f.1):=⟨f.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩
     let K:qd (qM (q0 c) f.1) (qS (q0 c) f.1):=⟨j.1,aP.le,b2.le⟩
     obtain⟨_,_,_,an⟩:=P _ _ g.1 g.2.1 d g.2.2.2.2.2.2
     have aG:(c (f,j)).1∈qd (qM (q0 c) f.1) (qS (q0 c) f.1):=(z6 N O g.1 g.2.1 d (H,K)).2
     have ap:=k _ _ g.1 g.2.1 d g.2.2.2.2.2.2 (c (f,j)) aG
     have b6:=k _ _ g.1 g.2.1 d g.2.2.2.2.2.2 f H.2;have aW:=k _ _ g.1 g.2.1 d g.2.2.2.2.2.2 j K.2
     have al:=qq qn (an H K)
     have aI:(t (⟨(m _ _ g.1 g.2.1 d g.2.2.2.2.2.2 H).1,
      (φ ⟨_,g.1.1⟩).2.1.trans (m _ _ g.1 g.2.1 d g.2.2.2.2.2.2 H).2.1,
      (m _ _ g.1 g.2.1 d g.2.2.2.2.2.2 H).2.2.trans (φ ⟨_,g.2.1.1⟩).2.2⟩,
      ⟨(m _ _ g.1 g.2.1 d g.2.2.2.2.2.2 K).1,
       (φ ⟨_,g.1.1⟩).2.1.trans (m _ _ g.1 g.2.1 d g.2.2.2.2.2.2 K).2.1,
       (m _ _ g.1 g.2.1 d g.2.2.2.2.2.2 K).2.2.trans (φ ⟨_,g.2.1.1⟩).2.2⟩)).1 =
      (t (F f,F j)).1:=
      qq (fun q=>(t q).1) (vP (qb b6.symm) (qb aW.symm))
     exact ap.trans (al.symm.trans aI)
private theorem vl : (¬ ∃ φ : qI ≃ₜ qI, qk φ qW = za) ∧ (¬ ∃ φ : qI ≃ₜ qI, qk φ qW = xv) ∧
 (¬ ∃ φ : qI ≃ₜ qI, qk φ za = xv) := by
 let a:qI:=⟨1/2,by norm_num,by norm_num⟩;refine⟨fun⟨φ,hφ⟩=> ?_,fun⟨φ,hφ⟩=> ?_,fun⟨φ,hφ⟩=> ?_⟩
 · obtain⟨b,_,_,_,i,_⟩:=(vY xx xa xn xf).mp ⟨φ,hφ⟩
   obtain⟨ψ',_,o,p,m,_⟩:=(vY xx xa xn xf).mp ⟨φ,hφ⟩;have u:=qq qn ((m a).mp (qb (vQ _)))
   change (ψ' a).1+(ψ' a).1-(ψ' a).1*(ψ' a).1=(ψ' a).1 at u
   have j:(ψ' a).1*(1-(ψ' a).1)=0:=by nlinarith
   rcases mul_eq_zero.mp j with h2|h2
   · have:a=i0:=ψ'.injective (o.symm▸qb h2);exact(by norm_num:(1/2:qa)≠0) (qq qn this)
   · have f:(ψ' a).1=1:=by linarith
     have:a=i1:=ψ'.injective (p.symm▸qb f);exact(by norm_num:(1/2:qa)≠1) (qq qn this)
 · obtain⟨b,_,t,s,i,_⟩:=(vY xx xa ji v7).mp ⟨φ,hφ⟩
   have h:=qq qn ((i a).mp (qb (vQ _)));change min 1 ((b a).1+(b a).1)=(b a).1 at h
   rcases qv 1 ((b a).1+(b a).1) with g|g
   · rw[qo g] at h
     have:a=i1:=b.injective (s.symm▸qb h.symm);exact(by norm_num:(1/2:qa)≠1) (qq qn this)
   · rw[qh g] at h
     have f:(b a).1=0:=by linarith
     have:a=i0:=b.injective (t.symm▸qb f);exact(by norm_num:(1/2:qa)≠0) (qq qn this)
 · obtain⟨b,_,t,s,_,k⟩:=(vY xn xf ji v7).mp ⟨φ,hφ⟩
   have r : ∀x:qI,(i0:qa)<x.1→x.1<(i1:qa)→za (x,x)≠x:=by
    intro x q d n;have h:x.1+x.1-x.1*x.1=x.1:=qq qn n;change 0<x.1 at q;change x.1<1 at d;nlinarith
   have c:=k i0 i1 (by simp[i0,i1]) (xn.2 i0).1 (xf i1).1 r;rw[t,s] at c
   obtain⟨x,_,d,l⟩:=c.mpr ⟨a,by simp[i0,a],
    by simp[i1,a];norm_num,qb (by change min 1 (1/2+1/2:qa)=1;norm_num)⟩
   have h:x.1+x.1-x.1*x.1=1:=qq qn l;change x.1<1 at d
   have:(1-x.1)*(1-x.1)=0:=by linarith
   nlinarith
private def js : Set qa :=
 (Set.range fun k : ℕ => 1-1/(2:qa)^k)∪{1}
private theorem xe : js ⊆ qd (0 : qa) 1 ∧ zI js ∧ (0 : qa) ∈ js ∧ (1 : qa) ∈ js := by
 have c : ∀k : ℕ,(1-1/(2:qa)^k)∈qd (0:qa) 1:=fun k=>by
  have p:1≤(2:qa)^k:=one_le_pow₀ (by norm_num)
  exact⟨zo.mpr (div_le_one_of_le₀ p (by positivity)),
   by linarith [show (0:qa)<1/2^k by positivity]⟩
 refine⟨?_,?_,zA ⟨0,by norm_num⟩,z1 rfl⟩
 · rintro r (⟨k,rfl⟩|rfl)
   · exact c k
   · exact⟨qx,qE 1⟩
 · refine IsSeqClosed.isClosed fun u a hu ha=> ?_
   by_cases i:a=1
   · exact z1 i
   · have s:Tendsto (fun k : ℕ => 1-1/(2:qa)^k) q6 (nhds 1):=by
      have h:=(z3 (x:=(1:qa))).sub
       (by simpa only[one_div,inv_pow] using
           xz (by norm_num:(0:qa)≤2⁻¹) (by norm_num))
      rw[sub_zero] at h;simpa only[one_div] using h
     have q:a<1:=qy (le_of_tendsto ha (xt fun n=>by
      have o:u n∈qd (0:qa) 1:=by
       rcases hu n with ⟨k,b⟩|b
       · rw[←b];exact c k
       · rw[b];exact⟨qx,qE 1⟩
      exact o.2)) i
     let mid:=(a+1)/2;obtain⟨K,t⟩:=(s.eventually (v1 (by dsimp[mid];linarith:mid<1))).exists
     have g:(js∩Iic mid).Finite:=by
      refine((Finset.range K).image (fun k : ℕ => 1-1/(2:qa)^k)).finite_toSet.subset ?_
      rintro r ⟨⟨k,rfl⟩|rfl,d⟩
      · simp only[Finset.coe_image,Finset.coe_range,mem_image,Set.mem_Iio]
        refine⟨k,qH fun m=> ?_,rfl⟩
        have j:1-1/(2:qa)^K≤1-1/(2:qa)^k:=
         sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) m)) 1
        have f:1-1/(2:qa)^k≤mid:=d;linarith
      · have f:(1:qa)≤(a+1)/2:=d;linarith
     have l : ∀ᶠ n in q6,u n∈js∩Iic mid:=(ha.eventually (je (by dsimp[mid];linarith:a<mid))).mono
      fun n hn=>⟨hu n,hn.le⟩
     exact(g.isClosed.mem_of_tendsto ha l).1
private noncomputable def j0 (s : ℕ → Bool) (r : qa) : Bool :=
 @dite _ (∃k : ℕ,r=1-1/(2:qa)^k) (qY _) (fun h=>s (kd h)) (fun _=>false)
private noncomputable def jy (s : ℕ → Bool) : zY 0 1 :=
 ja xe.2.1 xe.2.2.1 xe.2.2.2 (j0 s)
private theorem kC (s : ℕ → Bool) : qK (jy s) i0 ∧ zD (jy s) ∧ qA (jy s) i1 := by
 obtain⟨a,b,c,_,_⟩:=vv xe.1 xe.2.1 xe.2.2.1 xe.2.2.2 (j0 s);exact⟨a,b,c⟩
private theorem kg : ∀ f h : ℕ → Bool, (∃ φ : qI ≃ₜ qI, qk φ (jy f) = jy h) → f = h := by
  intro f h ⟨φ,hφ⟩;obtain⟨F,_,a0,v,D⟩:=vv xe.1 xe.2.1 xe.2.2.1 xe.2.2.2 (j0 f)
  obtain⟨a2,_,X,M,G⟩:=vv xe.1 xe.2.1 xe.2.2.1 xe.2.2.2 (j0 h)
  obtain⟨m,g,h0,h1,H,K⟩:=(vY F a0 a2 X).mp ⟨φ,hφ⟩;let b (k : ℕ):qI:=⟨1-1/(2:qa)^k,xe.1 (zA ⟨k,rfl⟩)⟩
  have a:zV (fun k : ℕ =>(b k:qa)):=fun j k a1=>
    sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num) a1)) 1
  have c : ∀k : ℕ,∀r∈vF (b k:qa) (b (k+1):qa),r∉js:=by
    rintro k r ⟨n,o⟩ (⟨j,rfl⟩|rfl)
    · rcases lt_or_ge j (k+1) with I|B
      · have:j≤k:=by omega
        exact n.not_ge (a.monotone this)
      · exact o.not_ge (a.monotone B)
    · have:(b (k+1):qa)<1:=by
        dsimp[b];linarith [show (0:qa)<1/(2:qa)^(k+1) by positivity]
      linarith
  have d : ∀k,jy f (b k,b k)=b k:=fun _=> q5.mp (v.symm▸zA ⟨_,rfl⟩);have l : ∀k : ℕ,m (b k)=b k:=by
    intro k;induction k with
    | zero=>
      have:b 0=i0:=qb (by dsimp[b,i0];norm_num);rwa[this]
    | succ k ih=>
      have C:(m (b (k+1))).1∈js:=M▸q5.mpr ((H (b (k+1))).mp (d (k+1)));have J:(m (b (k+1))).1<1:=by
        have:b (k+1) < i1:=qF.mp (by
          dsimp[b,i1];linarith [show (0:qa)<1/(2:qa)^(k+1) by positivity])
        have F:(m (b (k+1))).1<(m i1).1:=g this;rwa[h1] at F
      rcases C with ⟨j,hj⟩|(W:(m (b (k+1))).1=1)
      · have T:(b k).1<(b j).1:=by
          have Z:(m (b k)).1=(b k).1:=qq qn ih;have q:(m (b (k+1))).1=1-1/(2:qa)^j:=hj.symm
          change (b k).1<1-1/(2:qa)^j;rw[←q,←Z];exact g (qF.mp (a (jW k)))
        have U:k+1≤j:=by
          have:k<j:=by
            by_contra E;exact T.not_ge (a.monotone (q9 E))
          omega
        rcases q3 U with rfl|I
        · exact qb (hj.symm:(m (b (k+1))).1=1-1/(2:qa)^(k+1))
        · exfalso
          let w:=m.symm (b (k+1))
          have R:w.1∈js:=v▸q5.mpr ((H w).mpr (by
            rw[m.apply_symm_apply];exact q5.mp (M.symm▸zA ⟨k+1,rfl⟩)))
          have S:(b k).1<w.1:=by
            by_contra E
            have:=g.monotone (qP.mp (q9 E));rw[m.apply_symm_apply,ih] at this
            exact(a (jW k)).not_ge this
          have Y:w.1<(b (k+1)).1:=by
            by_contra B
            have:=g.monotone (qP.mp (q9 B));have p:(m (b (k+1))).1≤(b (k+1)).1:=by
              simpa[w,m.apply_symm_apply] using this
            have q:(m (b (k+1))).1=(b j).1:=hj.symm;rw[q] at p;exact(a I).not_ge p
          exact c k w.1 ⟨S,Y⟩ R
      · exact(J.ne W).elim
  have i : ∀(k : ℕ) (t : ℕ → Bool),j0 t (b k).1=t k:=fun k t=>by
    have P : ∃j : ℕ,(b k:qa)=1-1/(2:qa)^j:=⟨k,rfl⟩;dsimp only[j0];rw[jA P];congr 1
    exact a.injective (vd P).symm
  funext k
  have O:=D (b k).1 (b (k+1)).1 (zA ⟨k,rfl⟩) (zA ⟨k+1,rfl⟩) (a (jW k)) (c k)
  have N:=G (b k).1 (b (k+1)).1 (zA ⟨k,rfl⟩) (zA ⟨k+1,rfl⟩) (a (jW k)) (c k)
  rw[i k f] at O;rw[i k h] at N
  have s:=K (b k) (b (k+1)) (a (jW k)) (d k) (d (k+1)) (fun x n o L=> c k x.1 ⟨n,o⟩ (v▸q5.mpr L))
  rw[l k,l (k+1)] at s;apply Bool.eq_iff_iff.mpr
  rw[←O,←N]
  exact⟨fun⟨x,n,o,L⟩=>
      let ⟨y,u,A,hy⟩:=s.mp ⟨x,n,o,qb L⟩
      ⟨y,u,A,qq qn hy⟩,
    fun⟨y,u,A,hy⟩=>
      let ⟨x,V,Q,L⟩:=s.mpr ⟨y,u,A,qb hy⟩
      ⟨x,V,Q,qq qn L⟩⟩
private noncomputable def x2 : zY 0 1 :=
  { toFun := fun p => qB (qB.symm p.1 + qB.symm p.2)
    continuous_toFun := qB.continuous.comp
      ((qB.symm.continuous.comp qD).add
       (qB.symm.continuous.comp qz)) }
private theorem vN : ∃ φ : qI ≃ₜ qI, zV (fun x : qI => (φ x : qa)) ∧ qk φ za = x2 := by
 let c:vi≃ₜqI:=OrderIso.toHomeomorph
  { toFun := fun x : vi =>
      if x = ⊤ then i1
      else ⟨1-Real.exp (-x.toReal),zo.mpr (jP.mpr (neg_nonpos.mpr zh)),
        by linarith [v9 (-x.toReal)]⟩
    invFun:=fun u:qI=> if u.1=1 then ⊤ else ENNReal.ofReal (-Real.log (1-u.1))
    left_inv:=fun x=>by
      by_cases f:x = ⊤
      · simp[f,i1]
      · have n:1-Real.exp (-x.toReal)≠1:=by
          linarith [v9 (-x.toReal)]
        simp only[f,n,↓reduceIte,sub_sub_cancel,Real.log_exp,neg_neg,ENNReal.ofReal_toReal f]
    right_inv:=fun u=>by
      by_cases p:u.1=1
      · exact qb (by simp[p,i1])
      · have j:0<1-u.1:=zH.mpr (qy u.2.2 p)
        have m:0 ≤ -Real.log (1-u.1):=neg_nonneg.mpr (log_nonpos j.le (by linarith [u.2.1]))
        apply qb
        simp only[p,ENNReal.ofReal_ne_top,↓reduceIte,ENNReal.toReal_ofReal m,
          neg_neg,Real.exp_log j,ke]
    map_rel_iff':=fun {x y}=>by
      constructor
      · intro h
        by_cases i:y = ⊤
        · simp[i]
        · by_cases f:x = ⊤
          · exfalso
            change (if x = ⊤ then i1 else _).1≤(if y = ⊤ then i1 else _).1 at h
            simp only[f,i,↓reduceIte,i1] at h;linarith [v9 (-y.toReal)]
          · change (if x = ⊤ then i1 else _).1≤(if y = ⊤ then i1 else _).1 at h
            simp only[f,i,↓reduceIte] at h;have : -y.toReal ≤ -x.toReal:=jo.mp (by linarith)
            exact(j6 f i).mp (by linarith)
      · intro h
        change (if x = ⊤ then i1 else _).1≤(if y = ⊤ then i1 else _).1;by_cases i:y = ⊤
        · simp only[i,↓reduceIte,i1]
          by_cases f:x = ⊤
          · simp[f]
          · simp only[f,↓reduceIte];linarith [v9 (-x.toReal)]
        · have f:x ≠ ⊤ := ne_top_of_le_ne_top i h
          simp only[f,i,↓reduceIte]
          have:Real.exp (-y.toReal)≤Real.exp (-x.toReal):=jo.mpr (neg_le_neg ((j6 f i).mpr h))
          linarith}
 let φ:=c.symm.trans qB
 have d : ∀a:vi,(c a).1=if a = ⊤ then 1 else 1-Real.exp (-a.toReal):=
  fun a=>by dsimp[c];split_ifs<;>rfl
 have A:φ i0=i0:=by
  have o:c.symm i0=0:=c.injective (by
   rw[c.apply_symm_apply];exact qb (by simp[d];rfl))
  change qB (c.symm i0)=i0
  rw[o];exact qb (by change (if (0:vi) = ⊤ then (1:qa) else (0:vi).toReal/(1+(0:vi).toReal))=0;simp)
 have t:φ i1=i1:=by
  have r:c.symm i1 = ⊤ := c.injective (by
   rw[c.apply_symm_apply];exact qb (by simp[d];rfl))
  change qB (c.symm i1)=i1
  rw[r];exact qb (by change (if (⊤:vi) = ⊤ then (1:qa) else (⊤:vi).toReal/(1+(⊤:vi).toReal))=1;simp)
 refine⟨φ,zR A t,?_⟩
 ext⟨u,v⟩
 let a:=qB.symm u;let b:=qB.symm v;have s : ∀w,φ.symm w=c (qB.symm w):=fun _=>rfl
 change (qB (c.symm (za (c a,c b))):qa) =(qB (a+b):qa)
 suffices h:za (c a,c b)=c (a+b) by rw[h];simp
 by_cases l:a = ⊤
 · have g:c ⊤ = i1:=qb (by simp[d];rfl)
   rw[l,top_add,g,(xf _).1]
 · by_cases k:b = ⊤
   · have g:c ⊤ = i1:=qb (by simp[d];rfl)
     rw[k,add_top,g,(xf _).2]
   · have q:a+b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨l,k⟩
     apply qb
     change (c a).1+(c b).1-(c a).1*(c b).1=(c (a+b)).1
     simp only[d,l,k,q,↓reduceIte,ENNReal.toReal_add l k,neg_add,Real.exp_add];ring
private theorem v4 : ¬ ∃ m : C(vi × vi, vi), ∀ x y : qa, 0 < x → 0 < y →
 m (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y) := by
 rintro⟨m,hm⟩;have a : ∀c:qa,0<c→m (0,⊤)=ENNReal.ofReal c:=fun c hc=>by
  let u (n : ℕ):vi:=ENNReal.ofReal (c/((n:qa)+1));let v (n : ℕ):vi:=ENNReal.ofReal ((n:qa)+1)
  have i:Tendsto u q6 (nhds 0):=by
   rw[←ENNReal.ofReal_zero]
   exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (z3.div_atTop
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h:Tendsto v q6 (nhds ⊤):=by
   rw[ENNReal.tendsto_nhds_top_iff_nnreal];intro r;obtain⟨N,j⟩:=exists_nat_gt (r:qa)
   refine Filter.eventually_atTop.mpr ⟨N,fun n hn=> ?_⟩
   have d:(r:qa)<(n:qa)+1:=by
    have:(N:qa)≤(n:qa):=Nat.cast_le.mpr hn;linarith
   rw[←ENNReal.ofReal_coe_nnreal];exact(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr d
  have b : ∀n,m (u n,v n)=ENNReal.ofReal c:=fun n=>by
   have g:(0:qa)<(n:qa)+1:=by positivity
   rw[hm _ _ (k0 hc g) g,div_mul_cancel₀ c g.ne']
  exact xk (m.continuous.continuousAt.tendsto.comp (i.prodMk_nhds h)) (z3.congr fun n=>(b n).symm)
 have f:ENNReal.ofReal 1=ENNReal.ofReal 2:=(a 1 vt).symm.trans (a 2 (by norm_num))
 have:=qq ENNReal.toReal f;rw[xL qx,xL (by norm_num)] at this;norm_num at this
private theorem jC {m : zY 0 1} (l : qK m i0) (I : zD m) {z : qI} (v : qA m z) : 0 < z.1 ∧
 (∀ x y : qI, x.1 ≤ z.1 → y.1 ≤ z.1 → (m (x, y)).1 ≤ z.1) ∧
 (∀ x y : qI, x.1 ≤ z.1 → y.1 ≤ z.1 → max x.1 y.1 ≤ (m (x, y)).1) := by
 have f:0<z.1:=qy z.2.1 fun h0=>by
  have H:z=i0:=qb h0.symm;have O:m (i0,i1)=i0:=H▸(v i1).1;rw[(l.2 i1).1] at O
  exact one_ne_zero (qq qn O)
 have q : ∀x y:qI,x.1≤z.1→y.1≤z.1→(m (x,y)).1≤z.1:=by
  have k : ∀x y:qI,x.1≤y.1→y.1≤z.1→(m (x,y)).1≤z.1:=by
   intro x y G w;by_contra K
   have u:z.1<(m (x,y)).1:=qH K
   have A:zd (fun t:qa=>(m (qg t,x):qa)) (qd 0 y.1):=(qc.comp (m.continuous.comp
    (qU.prodMk qe))).continuousOn
   obtain⟨s,C,E⟩:=zw y.2.1 A
    ⟨by change (m (qg 0,x)).1≤z.1;rw[qr ⟨qE 0,qx⟩];change (m (i0,x)).1≤z.1
        rw[(l.2 x).1];exact G.trans w,
        by rw[zu y,I y x];exact u.le⟩
   let sI:qI:=⟨s,C.1,C.2.trans y.2.2⟩
   have J:m (sI,x)=z:=qb (by
    dsimp only at E;rwa[qr ⟨C.1,C.2.trans y.2.2⟩] at E)
   have B:zd (fun t:qa=>(m (sI,qg t):qa)) (qd 0 z.1):=(qc.comp (m.continuous.comp
    (qe.prodMk qU))).continuousOn
   obtain⟨r,F,D⟩:=zw z.2.1 B
    ⟨by change (m (sI,qg 0)).1≤y.1;rw[qr ⟨qE 0,qx⟩];change (m (sI,i0)).1≤y.1
        rw[(l.2 sI).2];exact C.2,
        by rw[zu z,(v sI).2];exact w⟩
   let rI:qI:=⟨r,F.1,F.2.trans z.2.2⟩
   have M:m (sI,rI)=y:=qb (by
    dsimp only at D;rwa[qr ⟨F.1,F.2.trans z.2.2⟩] at D)
   have o:m (x,y)=z:=by
    rw[←M,←l.1,I x sI,J,(v rI).1]
   exact u.ne (qq qn o).symm
  intro x y L N;rcases qv x.1 y.1 with h|h
  · exact k x y h N
  · rw[I x y];exact k y x h L
 let g:zY 0 z.1:=
  { toFun := fun p =>
      ⟨(m (⟨p.1.1,p.1.2.1,p.1.2.2.trans z.2.2⟩,⟨p.2.1,p.2.2.1,p.2.2.2.trans z.2.2⟩)).1,
       (m _).2.1,q _ _ p.1.2.2 p.2.2.2⟩
    continuous_toFun:=qi (qc.comp (m.continuous.comp
      ((qi (qc.comp qD) _).prodMk (qi (qc.comp qz) _)))) _}
 let h:=zg f;have i:qK (qk h g) i0:=by
  rw[←xg f];let d (a:qd (0:qa) z.1):qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩
  refine qG h ⟨fun a b c=>qb (by
   change (m (m (d a,d b),d c)).1=(m (d a,m (d b,d c))).1
   exact qq qn (l.1 _ _ _)),
   fun a=>⟨qb (by change (m (i0,d a)).1=a.1;exact qq qn (l.2 _).1),
    qb (by change (m (d a,i0)).1=a.1;exact qq qn (l.2 _).2)⟩⟩
 have j:qA (qk h g) i1:=by
  rw[←z9 f];let d (a:qd (0:qa) z.1):qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩
  exact zj h fun a=> ⟨qb (by change (m (z,d a)).1=z.1;exact qq qn (v _).1),
   qb (by change (m (d a,z)).1=z.1;exact qq qn (v _).2)⟩
 refine⟨f,q,fun x y L N=> ?_⟩
 have n:=(vg i j).2.1 (h ⟨x.1,x.2.1,L⟩) (h ⟨y.1,y.2.1,N⟩)
 simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,h,zg,g,sub_zero] at n
 exact q4 ((x3 f).mp ((qp _ _).trans n)) ((x3 f).mp ((zT _ _).trans n))
private theorem ky {m : zY 0 1} (o : qK m i0) :
 (∀ x y : qI, m (x, y) = i0 ∧ m (y, x) = i0 → x = i0 ∨ (x = i1 ∧ y = i1 ∧ m (i1, i1) = i0)) := by
 intro x y ⟨hxy,hyx⟩;have j : ∀a b:qI,m (a,b)=i0→m (b,a)=i0 → a=i0∨a=i1:=fun a b p k=>by
  by_contra h
  have r:0<a.1:=qy a.2.1 fun he=>h (zA (qb he.symm));have n:a.1<1:=qy a.2.2 fun he=>h (z1 (qb he))
  let Lb (t:qa):qa:=(m (b,qg t):qa)
  have s:zd Lb (qd 0 1):=(qc.comp (m.continuous.comp (qe.prodMk qU))).continuousOn
  have q:InjOn Lb (qd 0 1):=fun g c i d l=>by
   have f:m (b,⟨g,c⟩)=m (b,⟨i,d⟩):=qb (by
    simpa[Lb,qr c,qr d] using l)
   have u:=qq (fun w=>m (a,w)) f;simp only[←o.1,p,(o.2 _).1] at u;exact qq qn u
  exact(z7 s q (fun t _=>(m _).2) r n).1
   (by simp[Lb,zu a,k,i0])
 rcases j x y hxy hyx with rfl|rfl
 · exact zA rfl
 · rcases j y i1 hyx hxy with rfl|rfl
   · exfalso;rw[(o.2 i1).2] at hxy;exact one_ne_zero (qq qn hxy)
   · exact z1 ⟨rfl,rfl,hxy⟩
private noncomputable def qN (T : zY 0 1) (x y : qa) : qa :=
  let v := (T (qg |x|, qg |y|) : qa)
  if 0 ≤ x * y then v else -v
private theorem k5 {T : zY 0 1} (x y : qa) : qN T x y ∈ qd (-1 : qa) 1 := by
 have a:=(T (qg |x|,qg |y|)).2;dsimp[qN];split_ifs<;>constructor<;>linarith [a.1,a.2]
private noncomputable def q8 (T : zY 0 1) (k : qA T i0) : zY (-1) 1 where
  toFun p := ⟨qN T p.1.1 p.2.1, k5 p.1.1 p.2.1⟩
  continuous_toFun := by
    have b : Continuous (fun p : qd (-1 : qa) 1 × qd (-1 : qa) 1 =>
        (T (qg |p.1.1|, qg |p.2.1|) : qa)) :=
      qc.comp (T.continuous.comp
        ((qU.comp (qc.comp qD).abs).prodMk
         (qU.comp (qc.comp qz).abs)))
    refine qi (zF.mpr fun p => ?_) _
    have a : Continuous (fun q : qd (-1 : qa) 1 × qd (-1 : qa) 1 =>
        q.1.1 * q.2.1) :=
      (qc.comp qD).mul
        (qc.comp qz)
    rcases vC (p.1.1 * p.2.1) 0 with j | h0 | i
    · exact (b.neg.continuousAt (x := p)).congr
        ((a.continuousAt.eventually (je j)).mono fun q (d : q.1.1 * q.2.1 < 0) => by
          dsimp [qN]; rw [zL (kr.mpr d)])
    · have c : (T (qg |p.1.1|, qg |p.2.1|) : qa) = 0 := by
        have f : qg 0 = i0 := qb (by simp [qg, i0])
        rcases mul_eq_zero.mp h0 with hx | hy
        · rw [hx, x5, f, (k _).1]; rfl
        · rw [hy, x5, f, (k _).2]; rfl
      rw [ContinuousAt, q7]
      intro l h
      have g : qN T p.1.1 p.2.1 = 0 := by
        dsimp [qN]; rw [c]; split_ifs <;> ring
      refine ((q7.mp b.continuousAt) l h).mono fun q d => ?_
      change dist (T (qg |q.1.1|, qg |q.2.1|)).1 (T (qg |p.1.1|, qg |p.2.1|)).1 < l at d
      rw [c, vj, sub_zero, zi (T _).2.1] at d
      rw [g, vj, sub_zero]
      dsimp [qN]; split_ifs
      · rwa [zi (T _).2.1]
      · rwa [abs_neg, zi (T _).2.1]
    · exact (b.continuousAt (x := p)).congr
        ((a.continuousAt.eventually (v1 i)).mono fun q (d : 0 < q.1.1 * q.2.1) => by
          dsimp [qN]; rw [qO d.le])
private theorem xV {T : zY 0 1} (j : qK T i1) (b : qA T i0) :
    let m := q8 T b
    let e1 : qd (-1 : qa) 1 := ⟨1, by norm_num, qE 1⟩
    let em1 : qd (-1 : qa) 1 := ⟨-1, qE (-1), by norm_num⟩
    let e0 : qd (-1 : qa) 1 := ⟨0, by norm_num, by norm_num⟩
    qK m e1 ∧ zD m ∧ qA m e0 ∧ m (em1, em1) = e1 := by
 intro m e1 em1 e0;have B:zD T:=vU j b;have i:qg 0=i0:=qb (by simp[qg,i0])
 have p:qg 1=i1:=qb (by simp[qg,i1]);have D : ∀x:qI,qg x.1=x:=zu
 have a : ∀x y:qd (-1:qa) 1,qN T x.1 y.1 =
  (if x.1<0 then (-1:qa) else 1)*(if y.1<0 then (-1:qa) else 1) *
   (T (qg |x.1|,qg |y.1|):qa):=fun x y=>by
  rcases vC x.1 0 with f|f|f <;>
   rcases vC y.1 0 with h|h|h
  · have v:0≤x.1*y.1:=(mul_pos_of_neg_of_neg f h).le;simp[qN,f,h,v]
  · rw[h];dsimp[qN];rw[x5,i,(b _).2];change (if _ then (0:qa) else -0)=_*0;split_ifs<;>ring
  · have s : ¬0≤x.1*y.1:=kr.mpr (mul_neg_of_neg_of_pos f h);simp[qN,f,not_lt.mpr h.le,s]
  · rw[f];dsimp[qN];rw[x5,i,(b _).1];change (if _ then (0:qa) else -0)=_*0;split_ifs<;>ring
  · rw[f];dsimp[qN];rw[x5,i,(b _).1];change (if _ then (0:qa) else -0)=_*0;split_ifs<;>ring
  · rw[f];dsimp[qN];rw[x5,i,(b _).1];change (if _ then (0:qa) else -0)=_*0;split_ifs<;>ring
  · have s : ¬0≤x.1*y.1:=kr.mpr (mul_neg_of_pos_of_neg f h);simp[qN,not_lt.mpr f.le,h,s]
  · rw[h];dsimp[qN];rw[x5,i,(b _).2];change (if _ then (0:qa) else -0)=_*0;split_ifs<;>ring
  · have v:0≤x.1*y.1:=(mul_pos f h).le;simp[qN,not_lt.mpr f.le,not_lt.mpr h.le,v]
 have d : ∀x y:qd (-1:qa) 1,
  qg |qN T x.1 y.1| = T (qg |x.1|,qg |y.1|):=fun x y=>by
  have : |qN T x.1 y.1| = (T (qg |x.1|,qg |y.1|):qa):=by
   dsimp[qN];split_ifs
   · exact zi (T _).2.1
   · rw[abs_neg];exact zi (T _).2.1
  rw[this,zu]
 have c : ∀x y:qd (-1:qa) 1,(T (qg |x.1|,qg |y.1|):qa)≠0 →(if qN T x.1 y.1<0 then (-1:qa) else 1) =
  (if x.1<0 then (-1:qa) else 1)*(if y.1<0 then (-1:qa) else 1):=by
  intro x y C;have k:0<(T (qg |x.1|,qg |y.1|):qa):=qy (T _).2.1 (Ne.symm C);rw[a]
  by_cases f:x.1<0<;>by_cases h:y.1<0 <;>
   simp[f,h,k.not_gt,neg_lt_zero.mpr k]
 have hassoc : ∀x y z:qd (-1:qa) 1,m (m (x,y),z)=m (x,m (y,z)):=by
  intro x y z;apply qb
  change qN T (m (x,y)).1 z.1=qN T x.1 (m (y,z)).1;rw[a (m (x,y)) z,a x (m (y,z))]
  change _*_*(T (qg |qN T x.1 y.1|,qg |z.1|):qa) =_*_*(T (qg |x.1|,qg |qN T y.1 z.1|):qa)
  rw[d x y,d y z,j.1]
  set w:=(T (qg |x.1|,T (qg |y.1|,qg |z.1|)):qa)
  by_cases t:w=0
  · simp[t]
  · have E:(T (qg |x.1|,qg |y.1|):qa)≠0:=fun h0=>t (by
     have n:T (qg |x.1|,qg |y.1|)=i0:=qb h0
     dsimp[w];rw[←j.1,n,(b _).1];rfl)
    have A:(T (qg |y.1|,qg |z.1|):qa)≠0:=fun h0=>t (by
     have n:T (qg |y.1|,qg |z.1|)=i0:=qb h0
     dsimp[w];rw[n,(b _).2];rfl)
    change (if qN T x.1 y.1<0 then (-1:qa) else 1)*_*w =
     _*(if qN T y.1 z.1<0 then (-1:qa) else 1)*w
    rw[c x y E,c y z A];ring
 have g:zD m:=fun x y=>qb (by
  change qN T x.1 y.1=qN T y.1 x.1
  rw[a x y,a y x,B];ring)
 have l : ∀x,m (e1,x)=x∧m (x,e1)=x:=fun x=>by
  have o:m (e1,x)=x:=qb (by
   change qN T 1 x.1=x.1;have u:qg |x.1| = ⟨|x.1|,xU _,jq.mpr x.2⟩:=qr ⟨xU _,jq.mpr x.2⟩
   rw[a e1 x];dsimp[e1];rw[zL (by norm_num),jl vt,p,(j.2 _).1,u];by_cases f:x.1<0
   · simp[f,abs_of_neg f]
   · simp[f,abs_of_nonneg (le_of_not_gt f)])
  exact⟨o,(g x e1).trans o⟩
 have r:qA m e0:=fun x=>by
  have o:m (e0,x)=e0:=qb (by
   change qN T 0 x.1=0
   dsimp[qN];rw[x5,i,(b _).1];change (if _ then (0:qa) else -0)=0;split_ifs<;>ring)
  exact⟨o,(g x e0).trans o⟩
 have q:m (em1,em1)=e1:=qb (by
  change qN T (-1) (-1)=1
  dsimp[qN];rw[abs_neg,abs_one,p,(j.2 i1).1];norm_num;rfl)
 exact⟨⟨hassoc,l⟩,g,r,q⟩
private theorem vW {m : zY 0 1} (D : qK m i0) (hc : zD m) : m (i1, i1) = i0 ↔
 ∃ T : zY 0 1, qK T i1 ∧ zD T ∧ qA T i0 ∧
 ∃ l : qd (-1 : qa) 1 ≃ₜ qI, ∃ j : qA T i0, qk l (q8 T j) = m := by
  constructor
  · intro N
    obtain⟨z,hz,_⟩:=xJ vt D hc;obtain⟨H,aK,_⟩:=jC D hc hz;have aS:z.1<1:=qy z.2.2 fun a7=>by
      have:z=i1:=qb a7;rw[←this,(hz z).1] at N;exact H.ne' (qq qn N)
    let ι:qI≃ₜqI:=
      { toFun := fun x => m (i1, x)
        invFun:=fun x=>m (i1,x)
        left_inv:=fun x=>by dsimp;rw[←D.1,N,(D.2 x).1]
        right_inv:=fun x=>by dsimp;rw[←D.1,N,(D.2 x).1]
        continuous_toFun:=m.continuous.comp (qe.prodMk zP)
        continuous_invFun:=m.continuous.comp (qe.prodMk zP)}
    have E:StrictAnti (fun x:qI=>(ι x:qa)):=kv (D.2 i1).2 N;have S:ι z=z:=(hz i1).2
    let V:zY 0 z.1:=
      { toFun := fun p =>
          ⟨(m (⟨p.1.1,p.1.2.1,p.1.2.2.trans z.2.2⟩,⟨p.2.1,p.2.2.1,p.2.2.2.trans z.2.2⟩)).1,
           (m _).2.1,aK _ _ p.1.2.2 p.2.2.2⟩
        continuous_toFun:=qi (qc.comp (m.continuous.comp
          ((qi (qc.comp qD) _).prodMk (qi (qc.comp qz) _)))) _}
    let k:=(zg H).trans qL;let T:zY 0 1:=qk k V;have a0:qK T i1:=by
      have h0:k ⟨0,qE 0,H.le⟩=i1:=by
        simp[k,xg H,xR]
      rw[←h0];exact qG k (let n (a:qd (0:qa) z.1):qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩
       ⟨fun a b c=>qb (by
          change (m (m (n a,n b),n c)).1=(m (n a,m (n b,n c))).1
          exact qq qn (D.1 _ _ _)),
        fun a=>⟨qb (by change (m (i0,n a)).1=a.1;exact qq qn (D.2 _).1),
                  qb (by change (m (n a,i0)).1=a.1;exact qq qn (D.2 _).2)⟩⟩)
    have j:qA T i0:=by
      have C:k ⟨z.1,H.le,qE z.1⟩=i0:=by
        simp[k,z9 H,xS]
      rw[←C];exact zj k fun a=> (let n (a:qd (0:qa) z.1):qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩
       ⟨qb (by change (m (z,n a)).1=z.1;exact qq qn (hz _).1),
        qb (by change (m (n a,z)).1=z.1;exact qq qn (hz _).2)⟩)
    have aB:zD T:=vU a0 j
    let d (u:qI):qI:=⟨z.1*(1-u.1),zk H.le (zo.mpr u.2.2),
       (zr H.le (by linarith [u.2.1])).trans z.2.2⟩
    have K:Continuous d:=qi (qe.mul (qe.sub qc)) _
    have A : ∀u v:qI,d (T (u,v))=m (d u,d v):=fun u v=>by
      apply qb
      have a9 : ∀w:qI,((k.symm w:qd 0 z.1):qa)=(d w).1:=fun w=>by
        simp[k,jb,xl,zg,d]
      simp only[T,qk,ContinuousMap.coe_mk];have aj:(V (k.symm u,k.symm v):qa)=(m (d u,d v)).1:=by
        have Z:(⟨((k.symm u:qd 0 z.1):qa),(k.symm u).2.1,(k.symm u).2.2.trans z.2.2⟩:qI) =
          d u:=qb (a9 u)
        have al:(⟨((k.symm v:qd 0 z.1):qa),(k.symm v).2.1,(k.symm v).2.2.trans z.2.2⟩:qI) =
          d v:=qb (a9 v)
        exact qq (fun q=>(m q).1) (vP Z al)
      have ao : ∀r:qd 0 z.1,(d (k r)).1=r.1:=fun r=>by
        rw[←a9 (k r),q1]
      rw[ao,aj]
    let g (w:qd (-1:qa) 1):qI:=if 0≤w.1 then d (qg w.1) else ι (d (qg (-w.1)))
    have av:Continuous g:=by
      rw[zF];intro w;have aw:Continuous (fun q:qd (-1:qa) 1=>d (qg q.1)):=K.comp (qU.comp qc)
      have af:Continuous (fun q:qd (-1:qa) 1=>ι (d (qg (-q.1)))):=
        ι.continuous.comp (K.comp (qU.comp qc.neg))
      rcases vC w.1 0 with O|h0|ak
      · exact(af.continuousAt (x:=w)).congr
          ((qc.continuousAt.eventually (je O)).mono fun q (hq:q.1<0)=>(zL (kr.mpr hq)).symm)
      · have ah:d (qg w.1)=z:=qb (by
          rw[h0,qr ⟨qE 0,qx⟩];simp[d])
        have aD:ι (d (qg (-w.1)))=z:=by
          have:d (qg (-w.1))=z:=qb (by
            rw[h0,neg_zero,qr ⟨qE 0,qx⟩];simp[d])
          rw[this,S]
        have aA:g w=z:=by dsimp[g];rw[qO h0.ge];exact ah
        rw[ContinuousAt,aA,q7];intro ε an
        have ab:=(q7.mp (by simpa only[ContinuousAt,ah] using aw.continuousAt (x:=w))) ε an
        have aJ:=(q7.mp (by simpa only[ContinuousAt,aD] using af.continuousAt (x:=w))) ε an
        exact(ab.and aJ).mono fun q ⟨Z,al⟩=>by
          dsimp[g];split_ifs<;>assumption
      · exact(aw.continuousAt (x:=w)).congr
          ((qc.continuousAt.eventually (v1 ak)).mono fun q (hq:0<q.1)=>by dsimp[g];rw[qO hq.le])
    have B:StrictAnti (fun u:qI=>(d u:qa)):=fun aP aO hu=>by
      dsimp[d];nlinarith [qF.mpr hu]
    have R:StrictAnti (fun w:qd (-1:qa) 1=>(g w:qa)):=fun f i hw=>by
      have O:f.1 < i.1:=qF.mpr hw;have a4 : ∀q:qd (-1:qa) 1,0≤q.1→(d (qg q.1)).1≤z.1:=by
        intro q hq;rw[qr ⟨hq,q.2.2⟩];dsimp[d];nlinarith
      have aa : ∀q:qd (-1:qa) 1,q.1<0→z.1<(ι (d (qg (-q.1)))).1:=by
        intro q hq
        have ad:d (qg (-q.1))<z:=qF.mp (by
          rw[qr ⟨by linarith,by linarith [q.2.1]⟩];dsimp[d];nlinarith)
        simpa[S] using E ad
      by_cases C:0 ≤ f.1
      · have F:0 ≤ i.1:=C.trans O.le
        simp only[g,C,F,↓reduceIte];refine B (qF.mp ?_)
        rw[qr ⟨C,f.2.2⟩,qr ⟨F,i.2.2⟩];exact O
      · by_cases F:0 ≤ i.1
        · simp only[g,C,F,↓reduceIte];exact(a4 i F).trans_lt (aa f (qH C))
        · simp only[g,C,F,↓reduceIte]
          have aR:=qH C;have aQ:=qH F;refine E (qF.mp (B (qF.mp ?_)))
          rw[qr ⟨by linarith,by linarith [i.2.1]⟩,
              qr ⟨by linarith,by linarith [f.2.1]⟩];linarith
    have ae:g ⟨-1,qE (-1),by norm_num⟩=i1:=by
      have:d (qg 1)=i0:=qb (by
        rw[qr ⟨qx,qE 1⟩];simp[d,i0])
      simp[g,show ¬(0:qa) ≤ -1 by norm_num,this,ι,(D.2 i1).2]
    have aG:g ⟨1,by norm_num,qE 1⟩=i0:=by
      simp only[g,zero_le_one,↓reduceIte];exact qb (by rw[qr ⟨qx,qE 1⟩];simp[d,i0])
    have Y:kT g:=fun y=>by
      let s:=zg (by norm_num:(-1:qa)<1)
      have az:zd (fun t:qa=>(g (s.symm (qg t)):qa)) (qd 0 1):=(qc.comp (av.comp
          (s.symm.continuous.comp qU))).continuousOn
      obtain⟨t,ht,aN⟩:=jL qx az ⟨by
          have:s.symm (qg 1)=⟨1,by norm_num,qE 1⟩:=qb (by rw[qr ⟨qx,qE 1⟩];simp[s,zg])
          change (g (s.symm (qg 1))).1≤y.1;rw[this,aG];exact y.2.1,
         by
          have:s.symm (qg 0)=⟨-1,qE (-1),by norm_num⟩:=qb (by rw[qr ⟨qE 0,qx⟩];simp[s,zg])
          rw[this,ae];exact y.2.2⟩
      exact⟨s.symm (qg t),qb (by exact aN)⟩
    let o:qd (-1:qa) 1≃ₜqd (-1:qa) 1:=xN (-1) 1
    have P:zV (g ∘ o):=fun a b aH=> R (qF.mp (by
        have h' : a.1<b.1:=aH
        change -1+1-b.1 < -1+1-a.1;linarith))
    have M:kT (g ∘ o):=Y.comp o.surjective
    let l:qd (-1:qa) 1≃ₜqI:=o.symm.trans (StrictMono.orderIsoOfSurjective (g ∘ o) P M).toHomeomorph
    have a5 : ∀w,l w=g w:=fun w=>by
      change g (o (o.symm w))=g w;rw[o.apply_symm_apply]
    refine⟨T,a0,aB,j,l,j,?_⟩
    ext⟨y₁,y₂⟩
    obtain⟨f,rfl⟩ : ∃f,l f=y₁:=⟨l.symm y₁,l.apply_symm_apply y₁⟩
    obtain⟨i,rfl⟩ : ∃i,l i=y₂:=⟨l.symm y₂,l.apply_symm_apply y₂⟩
    have aq:(qk l (q8 T j)) (l f,l i)=g (q8 T j (f,i)):=by
      change l ((q8 T j) (l.symm (l f),l.symm (l i)))=_;rw[l.symm_apply_apply,l.symm_apply_apply,a5]
    change ((qk l (q8 T j)) (l f,l i)).1=(m (l f,l i)).1;rw[aq,a5,a5];congr 1
    have L : ∀v:qI,g ⟨v.1,by linarith [v.2.1],v.2.2⟩=d v:=fun v=>by
      simp[g,v.2.1,zu v]
    have J : ∀v:qI,g ⟨-v.1,by linarith [v.2.2],by linarith [v.2.1]⟩ =
        ι (d v):=fun v=>by
      by_cases a8:v.1=0
      · have ac:qg 0=i0:=qr ⟨qE 0,qx⟩
        have aE:d i0=z:=qb (by simp[d,i0])
        have Z:g ⟨-v.1,by linarith [v.2.2],by linarith [v.2.1]⟩=d (qg (-v.1)):=qO (by linarith)
        rw[Z,a8,neg_zero,ac,show v=i0 from qb a8,aE];exact S.symm
      · have aC:0<v.1:=qy v.2.1 (Ne.symm a8);simp[g,not_le.mpr (neg_lt_zero.mpr aC),zu v]
    by_cases C:0 ≤ f.1<;>by_cases F:0 ≤ i.1
    · have hp:0 ≤ f.1*i.1:=zk C F
      have I:q8 T j (f,i) =
          ⟨(T (qg f.1,qg i.1)).1,by linarith [(T (qg f.1,qg i.1)).2.1],(T (qg f.1,qg i.1)).2.2⟩:=
        qb (by simp[q8,qN,hp,abs_of_nonneg C,abs_of_nonneg F])
      rw[I,L,A];simp[g,C,F]
    · have X:=qH F
      have I:q8 T j (f,i) =⟨-(T (qg f.1,qg (-i.1))).1,by linarith [(T (qg f.1,qg (-i.1))).2.2],
            by linarith [(T (qg f.1,qg (-i.1))).2.1]⟩:=qb (by
        rcases q3 C with ai|aL
        · have Q:qg 0=i0:=qb (by simp[qg,i0])
          have a3:(T (qg |f.1|,qg |i.1|)).1=0:=by rw[←ai,x5,Q,(j _).1];rfl
          have W:(T (qg f.1,qg (-i.1))).1=0:=by rw[←ai,Q,(j _).1];rfl
          change qN T f.1 i.1 = -_;dsimp[qN];rw[a3,W];split_ifs<;>ring
        · simp[q8,qN,not_le.mpr (mul_neg_of_pos_of_neg aL X),zi C,abs_of_neg X])
      rw[I,J,A];simp only[g,C,F,↓reduceIte,ι,Homeomorph.homeomorph_mk_coe]
      dsimp[ι];rw[←D.1 (d (qg f.1)) i1,hc (d (qg f.1)) i1,D.1]
    · have U:=qH C
      have I:q8 T j (f,i) =⟨-(T (qg (-f.1),qg i.1)).1,by linarith [(T (qg (-f.1),qg i.1)).2.2],
            by linarith [(T (qg (-f.1),qg i.1)).2.1]⟩:=qb (by
        rcases q3 F with am|aF
        · have Q:qg 0=i0:=qb (by simp[qg,i0])
          have a3:(T (qg |f.1|,qg |i.1|)).1=0:=by rw[←am,x5,Q,(j _).2];rfl
          have W:(T (qg (-f.1),qg i.1)).1=0:=by rw[←am,Q,(j _).2];rfl
          change qN T f.1 i.1 = -_;dsimp[qN];rw[a3,W];split_ifs<;>ring
        · simp[q8,qN,not_le.mpr (mul_neg_of_neg_of_pos U aF),abs_of_neg U,zi F])
      rw[I,J,A];simp only[g,C,F,↓reduceIte,ι,Homeomorph.homeomorph_mk_coe];dsimp[ι];rw[D.1]
    · have U:=qH C;have X:=qH F
      have hp:0 ≤ f.1*i.1:=(mul_pos_of_neg_of_neg U X).le
      have I:q8 T j (f,i) =
          ⟨(T (qg (-f.1),qg (-i.1))).1,by linarith [(T (qg (-f.1),qg (-i.1))).2.1],(T (qg (-f.1),qg
            (-i.1))).2.2⟩:=
        qb (by simp[q8,qN,hp,abs_of_neg U,abs_of_neg X])
      rw[I,L,A];simp only[g,C,F,↓reduceIte,ι,Homeomorph.homeomorph_mk_coe]
      calc m (d (qg (-f.1)),d (qg (-i.1)))
          = m (m (i1,i1),m (d (qg (-f.1)),d (qg (-i.1)))):=by
              rw[N,(D.2 _).1]
        _=m (m (i1,d (qg (-f.1))),m (i1,d (qg (-i.1)))):=by
              rw[D.1 i1 i1,←D.1 i1 (d (qg (-f.1))),hc i1 (d (qg (-f.1))),D.1 (d (qg (-f.1)))
                i1,←D.1,hc (d (qg (-f.1))) i1]
  · rintro⟨T,a0,_,_,l,j,rfl⟩
    obtain⟨aM,_,_,ar⟩:=xV a0 j;let e1:qd (-1:qa) 1:=⟨1,by norm_num,qE 1⟩
    let em1:qd (-1:qa) 1:=⟨-1,qE (-1),by norm_num⟩;have a1:l e1=i0:=zQ (qG l aM) D
    have a6:l em1=i1:=by
      let s:=zg (by norm_num:(-1:qa)<1);have ab:s e1=i1:=z9 _;have ag:s em1=i0:=xg _
      let k:=s.symm.trans l
      have a2:k i1=i0:=by simp[k,←ab,a1]
      have ap:k i0≠i0:=fun h=>by
        have:=k.injective (h.trans a2.symm);exact zero_ne_one (qq qn this)
      have au:k i0=i1:=by
        by_contra ax
        have ak:0<(k i0).1:=qy (k i0).2.1 fun h=>ap (qb h.symm)
        have O:(k i0).1<1:=qy (k i0).2.2 fun h=>ax (qb h);let u:=k.symm i1
        have G:k u=i1:=k.apply_symm_apply i1;have aI:0<u.1:=qy u.2.1 fun h=>by
          have:u=i0:=qb h.symm;rw[this] at G;exact O.ne (qq qn G)
        have ay:u.1<1:=qy u.2.2 fun h=>by
          have:u=i1:=qb h;rw[this,a2] at G;exact zero_ne_one (qq qn G)
        exact(z7 (qc.comp (k.continuous.comp qU)).continuousOn
          (fun a ha b hb a7=>qq qn (k.injective (qb (by
            simpa[qr ha,qr hb] using a7))))
          (fun a _=>(k (qg a)).2) aI ay).2 (by change (k (qg u.1)).1=1;rw[zu u,G];rfl)
      simpa[k,←ag] using au
    rw[←a6,←a1];change l ((q8 T j) (l.symm (l em1),l.symm (l em1)))=l e1;rw[l.symm_apply_apply,ar]
private theorem jY {c p : zY 0 1} (af : qK c i1) (F : qA c i0) (a5 : qK p i1) (S : qA p i0) :
 (∃ k : qd (-1 : qa) 1 ≃ₜ qd (-1 : qa) 1, qk k (q8 c F) = q8 p S) ↔
 (∃ φ : qI ≃ₜ qI, qk φ c = p) := by
  let e1:qd (-1:qa) 1:=⟨1,by norm_num,qE 1⟩;let e0:qd (-1:qa) 1:=⟨0,by norm_num,by norm_num⟩
  constructor
  · rintro⟨k,hΦ⟩
    obtain⟨ay,_,az,_⟩:=xV af F;obtain⟨ao,_,al,_⟩:=xV a5 S;have V:k e1=e1:=zQ (hΦ▸qG k ay) ao
    have J:k e0=e0:=vx (hΦ▸zj k az) al
    have s : ∀u:qI,0≤(k ⟨u.1,by linarith [u.2.1],u.2.2⟩).1:=fun u=>by
      by_contra K
      have L:=qH K
      have X:zd (fun t:qa=> (k ⟨(qg t).1,by linarith [(qg t).2.1],(qg t).2.2⟩:qa)) (qd u.1 1):=
        (qc.comp (k.continuous.comp (qi (qc.comp qU) _))).continuousOn
      obtain⟨t,ht,U⟩:=zw u.2.2 X
        ⟨by simp only[zu u];exact L.le,
         by simp only[qr ⟨zero_le_one,le_refl (1:qa)⟩]
            change (0:qa)≤(k e1).1;rw[V];exact qx⟩
      have I:t∈qd (0:qa) 1:=⟨u.2.1.trans ht.1,ht.2⟩
      have a2:(⟨t,by linarith [I.1],I.2⟩:qd (-1:qa) 1)=e0:=k.injective (qb (by
          simp only[qr I] at U;exact U.trans (qq qn J).symm))
      have H:t=0:=qq qn a2;have ap:u.1=0:=qZ (H▸ht.1) u.2.1
      have:(⟨u.1,by linarith [u.2.1],u.2.2⟩:qd (-1:qa) 1)=e0:=qb ap
      rw[this,J] at L;exact lt_irrefl (0:qa) L
    let f (u:qI):qI:=
      let w:=k ⟨u.1,by linarith [u.2.1],u.2.2⟩
      ⟨w.1,s u,w.2.2⟩
    have a8:Continuous f:=qi (qc.comp (k.continuous.comp (qi qc _))) _
    have aa:f i0=i0:=qb (by change (k e0).1=0;exact qq qn J)
    have ar:f i1=i1:=qb (by change (k e1).1=1;exact qq qn V)
    have ad : ∀u:qI,(f u).1=(k ⟨u.1,by linarith [u.2.1],u.2.2⟩).1:=fun _=>rfl
    have O:Function.Injective f:=fun a b R=>qb
      (by have ac:=k.injective (qb ((ad a).symm.trans ((qq qn R).trans (ad b))))
          exact qq (fun w:qd (-1:qa) 1=>w.1) ac)
    have Y:zV (fun u:qI=>(f u:qa)):=fun a b R=>by
      have K:a.1<b.1:=qF.mpr R;by_contra ak
      have Z:(f b).1<(f a).1:=qy (q9 ak)
        fun h=>R.ne (O (qb h.symm))
      have X:zd (fun t:qa=>(f (qg t)).1) (qd 0 a.1):=(qc.comp (a8.comp qU)).continuousOn
      obtain⟨t,ht,U⟩:=zw a.2.1 X
        ⟨by change (f (qg 0)).1≤(f b).1;rw[qr ⟨qE 0,qx⟩];change (f i0).1≤(f b).1
            rw[aa];exact(f b).2.1,
         by rw[zu a];exact Z.le⟩
      have au:=O (qb (by
        simpa only[qr ⟨ht.1,ht.2.trans a.2.2⟩] using U))
      exact(ht.2.trans_lt K).ne (qq qn au)
    let φ:=v6 f a8 Y aa ar;have ab : ∀u,φ u=f u:=fun _=>rfl;refine⟨φ,?_⟩
    ext⟨y₁,y₂⟩
    obtain⟨i,rfl⟩ : ∃i,φ i=y₁:=⟨φ.symm y₁,φ.apply_symm_apply y₁⟩
    obtain⟨d,rfl⟩ : ∃d,φ d=y₂:=⟨φ.symm y₂,φ.apply_symm_apply y₂⟩
    have ae:((qk φ c) (φ i,φ d)).1=(f (c (i,d))).1:=by
      change (φ (c (φ.symm (φ i),φ.symm (φ d)))).1=_;rw[φ.symm_apply_apply,φ.symm_apply_apply];rfl
    change ((qk φ c) (φ i,φ d)).1=(p (φ i,φ d)).1;rw[ae,ab,ab]
    let o:qd (-1:qa) 1:=⟨i.1,by linarith [i.2.1],i.2.2⟩
    let n:qd (-1:qa) 1:=⟨d.1,by linarith [d.2.1],d.2.2⟩;have hc:=qq (fun op=>(op (k o,k n):qa)) hΦ
    simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply] at hc
    have h1:q8 c F (o,n) =⟨(c (i,d)).1,by linarith [(c (i,d)).2.1],(c (i,d)).2.2⟩:=qb (by
      simp[q8,qN,o,n,mul_nonneg i.2.1 d.2.1,zi i.2.1,zi d.2.1,zu])
    have h2:(q8 p S (k o,k n):qa)=(p (f i,f d)).1:=by
      have a1:0≤(k o).1:=s i;have a0:0≤(k n).1:=s d
      simp[q8,qN,mul_nonneg a1 a0,abs_of_nonneg a1,zi a0,qr ⟨a1,(k o).2.2⟩,qr ⟨a0,(k n).2.2⟩,f,o,n]
    exact(qq (fun w=>(k w).1) h1.symm).trans (hc.trans h2)
  · rintro⟨φ,rfl⟩
    have T:φ i0=i0:=vx (zj φ F) S;have h1:φ i1=i1:=zQ (qG φ af) a5;have Y:=zR T h1
    let g (w:qd (-1:qa) 1):qd (-1:qa) 1:=
      if 0≤w.1 then ⟨(φ (qg w.1)).1,by linarith [(φ (qg w.1)).2.1],(φ (qg w.1)).2.2⟩
      else ⟨-(φ (qg (-w.1))).1,by linarith [(φ (qg (-w.1))).2.2],by linarith [(φ (qg (-w.1))).2.1]⟩
    let gi (w:qd (-1:qa) 1):qd (-1:qa) 1:=
      if 0≤w.1 then ⟨(φ.symm (qg w.1)).1,by linarith [(φ.symm (qg w.1)).2.1],(φ.symm (qg w.1)).2.2⟩
      else ⟨-(φ.symm (qg (-w.1))).1,by linarith [(φ.symm (qg (-w.1))).2.2],
        by linarith [(φ.symm (qg (-w.1))).2.1]⟩
    have E:qg 0=i0:=qb (by simp[qg,i0])
    have M : ∀(m:qI≃ₜqI),m i0=i0→m.symm i0=i0 →∀w:qd (-1:qa) 1,(let a:qd (-1:qa) 1:=
          if 0≤w.1 then ⟨(m (qg w.1)).1,by linarith [(m (qg w.1)).2.1],(m (qg w.1)).2.2⟩
          else ⟨-(m (qg (-w.1))).1,by linarith [(m (qg (-w.1))).2.2],by linarith [(m (qg
            (-w.1))).2.1]⟩
         if 0≤a.1 then (m.symm (qg a.1)).1 else -(m.symm (qg (-a.1))).1)=w.1:=by
      intro m A aA w;dsimp;by_cases B:0≤w.1
      · simp only[B,↓reduceIte,(m _).2.1,zu,Homeomorph.symm_apply_apply];rw[qr ⟨B,w.2.2⟩]
      · have ah:=qH B
        have s:0<(m (qg (-w.1))).1:=by
          by_contra an
          have a2:m (qg (-w.1))=i0:=qb (qZ (q9 an) (m _).2.1)
          have:=qq qn (m.injective (a2.trans A.symm))
          rw[qr ⟨by linarith,by linarith [w.2.1]⟩] at this;change -w.1=0 at this;linarith
        simp only[B,↓reduceIte,not_le.mpr (neg_lt_zero.mpr s),neg_neg,zu,q1]
        rw[qr ⟨by linarith,by linarith [w.2.1]⟩,neg_neg]
    have P : ∀(m:qI≃ₜqI),m i0=i0 →Continuous (fun w:qd (-1:qa) 1=>
          if 0≤w.1 then (m (qg w.1)).1 else -(m (qg (-w.1))).1):=by
      intro m A;rw[zF];intro w
      have ag:Continuous (fun q:qd (-1:qa) 1=>(m (qg q.1)).1):=qc.comp (m.continuous.comp
          (qU.comp qc))
      have a4:Continuous (fun q:qd (-1:qa) 1=> -(m (qg (-q.1))).1):=(qc.comp (m.continuous.comp
          (qU.comp qc.neg))).neg
      rcases vC w.1 0 with K|a3|Z
      · exact(a4.continuousAt (x:=w)).congr
          ((qc.continuousAt.eventually (je K)).mono fun q (hq:q.1<0)=>by dsimp;rw[zL (kr.mpr hq)])
      · rw[ContinuousAt,q7];intro ε a9
        have ai:(m (qg w.1)).1=0:=by rw[a3,E,A];rfl
        have am : -(m (qg (-w.1))).1=0:=by rw[a3,neg_zero,E,A];simp[i0]
        have av:(if 0≤w.1 then (m (qg w.1)).1 else -(m (qg (-w.1))).1)=0:=by
          rw[a3,qO (qE 0),E,A];rfl
        rw[av]
        exact(((q7.mp (ag.continuousAt (x:=w))) ε a9).and
          ((q7.mp (a4.continuousAt (x:=w))) ε a9)).mono
          fun q ⟨D,a6⟩=>by dsimp only at D a6;rw[ai] at D;rw[am] at a6;split_ifs<;>assumption
      · exact(ag.continuousAt (x:=w)).congr
          ((qc.continuousAt.eventually (v1 Z)).mono fun q (hq:0<q.1)=>by dsimp;rw[qO hq.le])
    have W:φ.symm i0=i0:=φ.injective (by simp[T])
    let k:qd (-1:qa) 1≃ₜqd (-1:qa) 1:=
      { toFun := g, invFun := gi
        left_inv:=fun w=>qb (by
          have D:(gi (g w)).1=if 0≤(g w).1 then (φ.symm (qg (g w).1)).1
              else -(φ.symm (qg (-(g w).1))).1:=by by_cases h:0≤(g w).1<;>simp[gi,h]
          rw[D];exact M φ T W w)
        right_inv:=fun w=>qb (by
          have D:(g (gi w)).1=if 0≤(gi w).1 then (φ (qg (gi w).1)).1
              else -(φ (qg (-(gi w).1))).1:=by by_cases h:0≤(gi w).1<;>simp[g,h]
          rw[D];exact M φ.symm W T w)
        continuous_toFun:=qi
          ((P φ T).congr fun w=>by change _=(g w).1;by_cases B:0≤w.1<;>simp[g,B]) _
        continuous_invFun:=qi
          ((P φ.symm W).congr fun w=>by change _=(gi w).1;by_cases B:0≤w.1<;>simp[gi,B]) _}
    refine⟨k,?_⟩
    ext⟨u,v⟩
    obtain⟨x,rfl⟩ : ∃x,k x=u:=⟨k.symm u,k.apply_symm_apply u⟩
    obtain⟨y,rfl⟩ : ∃y,k y=v:=⟨k.symm v,k.apply_symm_apply v⟩
    simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
    have r : ∀w,qg |(k w).1| = φ (qg |w.1|):=fun w=>by
      change qg |(g w).1| = _;dsimp[g];split_ifs with B
      · rw[zi (φ _).2.1,zi B,zu]
      · rw[abs_neg,zi (φ (qg (-w.1))).2.1,abs_of_neg (qH B),zu]
    have j : ∀w,0≤w.1↔0≤(k w).1:=fun w=>by
      change 0≤w.1↔0≤(g w).1;dsimp[g];split_ifs with B
      · exact⟨fun _=>(φ _).2.1,fun _=>B⟩
      · have ah:=qH B
        have hp:0<(φ (qg (-w.1))).1:=by
          have ax:(φ i0).1<(φ (qg (-w.1))).1:=Y (qF.mp (by
            rw[qr ⟨by linarith,by linarith [w.2.1]⟩];change (0:qa) < -w.1;linarith))
          rwa[T] at ax
        exact⟨fun h=>(B h).elim,fun h=>(by linarith:False).elim⟩
    have l : ∀w,w.1=0↔(k w).1=0:=fun w=> ⟨fun h=>by
        have:w=e0:=qb h;subst this
        have G:(g e0).1=(φ (qg 0)).1:=by dsimp[g,e0];rw[qO (qE 0)]
        change (g e0).1=0;rw[G,E,T];rfl,
       fun h=>by
        have:k e0=e0:=qb (by
          have G:(g e0).1=(φ (qg 0)).1:=by dsimp[g,e0];rw[qO (qE 0)]
          change (g e0).1=0;rw[G,E,T];rfl)
        exact qq qn (k.injective ((qb h).trans this.symm))⟩
    set t:=c (qg |x.1|,qg |y.1|)
    have N:((q8 c F) (x,y)).1=if 0≤x.1*y.1 then t.1 else -t.1:=rfl
    have a7:qN (qk φ c) (k x).1 (k y).1 =
        if 0≤(k x).1*(k y).1 then (φ t).1 else -(φ t).1:=by
      dsimp[qN];rw[r x,r y];have hc:(qk φ c) (φ (qg |x.1|),φ (qg |y.1|))=φ t:=by
        change φ (c (φ.symm (φ _),φ.symm (φ _)))=φ t;rw[φ.symm_apply_apply,φ.symm_apply_apply]
      rw[hc]
    have aq : ∀w:qd (-1:qa) 1,(g w).1 =if 0≤w.1 then (φ (qg w.1)).1 else -(φ (qg (-w.1))).1:=
      fun w=>by dsimp only[g];split_ifs<;>rfl
    change (g ((q8 c F) (x,y))).1=qN (qk φ c) (k x).1 (k y).1;rw[aq,N,a7];by_cases Q:0≤x.1*y.1
    · have C:0≤(k x).1*(k y).1:=by
        rcases q3 Q with aj|hp
        · rcases mul_eq_zero.mp aj.symm with hx|hy
          · rw[(l x).mp hx,zero_mul]
          · rw[(l y).mp hy,mul_zero]
        · rcases mul_pos_iff.mp hp with ⟨hx,hy⟩|⟨hx,hy⟩
          · exact zk ((j x).mp hx.le) ((j y).mp hy.le)
          · exact(mul_pos_of_neg_of_neg (qH fun h=>hx.not_ge ((j x).mpr h))
              (qH fun h=>hy.not_ge ((j y).mpr h))).le
      rw[qO Q,qO t.2.1,qO C,zu]
    · have C : ¬0≤(k x).1*(k y).1:=by
        have hn:=qH Q;refine kr.mpr ?_
        rcases mul_neg_iff.mp hn with ⟨hx,hy⟩|⟨hx,hy⟩
        · exact mul_neg_of_pos_of_neg
            (qy ((j x).mp hx.le) fun h=>hx.ne' ((l x).mpr h.symm))
            (qH fun h=>hy.not_ge ((j y).mpr h))
        · exact mul_neg_of_neg_of_pos
            (qH fun h=>hx.not_ge ((j x).mpr h))
            (qy ((j y).mp hy.le) fun h=>hy.ne' ((l y).mpr h.symm))
      rw[zL Q,zL C];by_cases H:t.1=0
      · rw[H,neg_zero,qO (qE 0),E,show t=i0 from qb H,T];change (0:qa) = -0;ring
      · have aw:0<t.1:=qy t.2.1 (Ne.symm H);rw[zL (kr.mpr (neg_lt_zero.mpr aw)),neg_neg,zu]
private noncomputable def ku : zY 0 1 :=
  let a : zY (-1 / 2) 1 :=
    { toFun := fun p => ⟨p.1.1 * p.2.1,
        by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2],
        by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩
      continuous_toFun := qi
        ((qc.comp qD).mul
         (qc.comp qz)) _ }
  qk ((zg (by norm_num : (-1 / 2 : qa) < 1)).trans qL) a
private theorem jX :
    let z : qI := ⟨2 / 3, by norm_num, by norm_num⟩
    qK ku i0 ∧ zD ku ∧ qA ku z ∧
    0 < z.1 ∧ z.1 < 1 ∧ (ku (i1, i1)).1 = 1 / 2 := by
 intro z;let h:=(zg (by norm_num:(-1/2:qa)<1)).trans qL;have i:h ⟨1,by norm_num,qE 1⟩=i0:=by
  simp[h,z9,xS]
 have g:h ⟨0,by norm_num,by norm_num⟩=z:=qb (by dsimp[h,zg,xl,z];rw[xl];norm_num)
 refine⟨?_,?_,?_,by dsimp[z];norm_num,by dsimp[z];norm_num,?_⟩
 · rw[←i];exact qG h
    ⟨fun a b c=>qb (mul_assoc a.1 b.1 c.1),fun a=>⟨qb (one_mul a.1),qb (mul_one a.1)⟩⟩
 · exact xj h fun a b=>qb (mul_comm a.1 b.1)
 · rw[←g];exact zj h
    fun a=>⟨qb (zero_mul a.1),qb (mul_zero a.1)⟩
 · have f:h.symm i1=⟨-1/2,qE _,by norm_num⟩:=h.injective (by rw[h.apply_symm_apply];simp[h,xg,xR])
   have d:(ku (i1,i1)).1=(h ⟨(-1/2)*(-1/2),by norm_num,by norm_num⟩).1:=by
    exact qq (fun u:qd (-1/2:qa) 1=>
     (h ⟨u.1*u.1,by nlinarith [u.2.1,u.2.2],by nlinarith [u.2.1,u.2.2]⟩).1) f
   rw[d];change 0+1-((-1/2)*(-1/2) - -1/2)/(1 - -1/2)=1/2;norm_num
private noncomputable def xY : zY 0 1 where
  toFun p :=
    let v := if p.1.1 ≤ 1 / 2 ∧ p.2.1 ≤ 1 / 2 then max p.1.1 p.2.1
      else 1 / 2 + min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2|
    ⟨v, by
      dsimp [v]; split_ifs
      · exact z4 p.1.2.1
      · linarith [ze (xU (p.1.1 - 1 / 2)) (xU (p.2.1 - 1 / 2))],
     by
      dsimp [v]; split_ifs with h
      · linarith [q4 h.1 h.2]
      · have r : |p.1.1 - 1 / 2| ≤ 1 / 2 := jq.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
        linarith [(ql |p.1.1 - 1 / 2| |p.2.1 - 1 / 2|).trans r]⟩
  continuous_toFun := by
    have k : ∀ p : qI × qI,
        (if p.1.1 ≤ 1 / 2 ∧ p.2.1 ≤ 1 / 2 then max p.1.1 p.2.1
         else 1 / 2 + min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2|) =
        if max p.1.1 p.2.1 ≤ 1 / 2 then 1 / 2 - min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2|
        else 1 / 2 + min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2| := fun p => by
      by_cases h : p.1.1 ≤ 1 / 2 ∧ p.2.1 ≤ 1 / 2
      · rw [qO h, qO (q4 h.1 h.2),
            j7 (by linarith [h.1]), j7 (by linarith [h.2])]
        rcases qv p.1.1 p.2.1 with g | j
        · rw [qf g, qh (by linarith)]; ring
        · rw [qm j, qo (by linarith)]; ring
      · rw [zL h, zL (fun c => h (max_le_iff.mp c))]
    refine qi (Continuous.congr ?_ fun p => (k p).symm) _
    rw [zF]; intro p
    have c : Continuous (fun q : qI × qI => min |q.1.1 - 1 / 2| |q.2.1 - 1 / 2|) :=
      (((qc.comp qD).sub qe).abs).min
      (((qc.comp qz).sub qe).abs)
    have b : Continuous (fun q : qI × qI => max q.1.1 q.2.1) :=
      (qc.comp qD).max
      (qc.comp qz)
    rcases vC (max p.1.1 p.2.1) (1 / 2) with m | h0 | i
    · exact ((qe.sub c).continuousAt (x := p)).congr
        ((b.continuousAt.eventually (je m)).mono fun q (a : max q.1.1 q.2.1 < 1 / 2) => by
          dsimp; rw [qO a.le])
    · have d : min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2| = 0 := by
        rcases max_choice p.1.1 p.2.1 with hp | hp <;> (rw [hp] at h0; simp [h0])
      have n : (if max p.1.1 p.2.1 ≤ 1 / 2 then 1 / 2 - min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2|
          else 1 / 2 + min |p.1.1 - 1 / 2| |p.2.1 - 1 / 2|) = 1 / 2 := by
        rw [qO h0.le, d]; ring
      rw [ContinuousAt, n, q7]; intro s f
      have l : Tendsto (fun q : qI × qI => min |q.1.1 - 1 / 2| |q.2.1 - 1 / 2|)
          (nhds p) (nhds 0) := by simpa only [ContinuousAt, d] using c.continuousAt (x := p)
      refine ((q7.mp l) s f).mono fun q a => ?_
      rw [vj, sub_zero] at a
      split_ifs with o
      · rw [vj]
        have : 1 / 2 - min |q.1.1 - 1 / 2| |q.2.1 - 1 / 2| - 1 / 2 =
            -min |q.1.1 - 1 / 2| |q.2.1 - 1 / 2| := by ring
        rwa [this, abs_neg]
      · rw [vj, zG]; exact a
    · exact ((qe.add c).continuousAt (x := p)).congr
        ((b.continuousAt.eventually (v1 i)).mono fun q (a : 1 / 2 < max q.1.1 q.2.1) => by
          dsimp; rw [zL (kr.mpr a)])
private theorem jB :
    let c : qI := ⟨1 / 2, by norm_num, by norm_num⟩
    qK xY i0 ∧ zD xY ∧ qA xY c ∧
    (∀ x : qI, xY (x, x) = x) ∧ xY (i1, i1) = i1 := by
 intro c
 have hd : ∀x y:qI,|(xY (x,y)).1-1/2| =
  min |x.1-1/2| |y.1-1/2| := fun x y=>by
  change |(if x.1≤1/2∧y.1≤1/2 then max x.1 y.1 else _)-1/2| = _;split_ifs with h
  · rw[j7 (by linarith [q4 h.1 h.2]),
     j7 (by linarith [h.1]),j7 (by linarith [h.2])]
    rcases qv x.1 y.1 with n|o
    · rw[qf n,qh (by linarith)]
    · rw[qm o,qo (by linarith)]
  · rw[zG,zi (ze (xU _) (xU _))]
 have i : ∀x y:qI,(xY (x,y)).1≤1/2 ↔
  (x.1≤1/2∧y.1≤1/2)∨min |x.1-1/2| |y.1-1/2| = 0:=fun x y=>by
  change (if x.1≤1/2∧y.1≤1/2 then max x.1 y.1 else _)≤1/2↔_;split_ifs with h
  · exact⟨fun _=>zA h,fun _=>q4 h.1 h.2⟩
  · refine⟨fun s=>z1 (qZ (by linarith) (ze (xU _) (xU _))),
     fun hr=> ?_⟩
    rcases hr with h'|h0
    · exact(h h').elim
    · linarith
 have heq_of : ∀a b:qI,|a.1-1/2| = |b.1-1/2| →(a.1≤1/2↔b.1≤1/2) → a=b:=fun a b m h2=>qb (by
  by_cases r:a.1≤1/2
  · have t:=h2.mp r;rw[j7 (by linarith),j7 (by linarith)] at m;linarith
  · have t:1/2<b.1:=qH fun h=>r (h2.mpr h)
    rw[jl (by linarith),jl (by linarith)] at m;linarith)
 have hassoc : ∀x y z:qI,
  xY (xY (x,y),z)=xY (x,xY (y,z)):=fun x y z=>by
  refine heq_of _ _ (by rw[hd,hd,hd,hd,xq]) ?_
  rw[i,i,i,i,hd,hd,xq];by_cases g:min |x.1-1/2| (min |y.1-1/2| |z.1-1/2|)=0
  · exact⟨fun _=>z1 g,fun _=>z1 g⟩
  · have q:min |x.1-1/2| |y.1-1/2| ≠ 0:=fun h=> g (by rw[←xq,h,qo (xU _)])
    have p:min |y.1-1/2| |z.1-1/2| ≠ 0:=fun h=> g (by rw[h,qh (xU _)])
    simp only[g,q,p,or_false,and_assoc]
 have d:zD xY:=fun x y=>qb (by
  change (if x.1≤1/2∧y.1≤1/2 then max x.1 y.1 else 1/2+min |x.1-1/2| |y.1-1/2|) =
   (if y.1≤1/2∧x.1≤1/2 then max y.1 x.1 else 1/2+min |y.1-1/2| |x.1-1/2|)
  by_cases h:x.1≤1/2∧y.1≤1/2
  · rw[qO h,qO ⟨h.2,h.1⟩,kc]
  · rw[zL h,zL (fun h'=>h ⟨h'.2,h'.1⟩),jv])
 have j : ∀x:qI,xY (i0,x)=x∧xY (x,i0)=x:=fun x=>by
  have k:xY (i0,x)=x:=qb (by
   change (if (0:qa)≤1/2∧x.1≤1/2 then max 0 x.1 else _)=x.1;split_ifs with h
   · exact qf x.2.1
   · have u:1/2<x.1:=qH fun h'=>h ⟨by norm_num,h'⟩
     change 1/2+min |(0:qa)-1/2| |x.1-1/2| = x.1
     have m : |(0:qa)-1/2| = 1/2:=by norm_num
     rw[m,jl (by linarith),qh (by linarith [x.2.2])];ring)
  exact⟨k,(d x i0).trans k⟩
 have l:qA xY c:=fun x=>by
  have k:xY (c,x)=c:=qb (by
   change (if (1/2:qa)≤1/2∧x.1≤1/2 then max (1/2) x.1 else 1/2+min |(1/2:qa)-1/2| |x.1-1/2|)=1/2
   split_ifs with h
   · exact qm h.2
   · simp)
  exact⟨k,(d x c).trans k⟩
 have f : ∀x:qI,xY (x,x)=x:=fun x=>qb (by
  change (if x.1≤1/2∧x.1≤1/2 then max x.1 x.1 else _)=x.1;split_ifs with h
  · exact vQ _
  · have u:1/2<x.1:=qH fun h'=>h ⟨h',h'⟩
    rw[jw,jl (by linarith)];ring)
 exact⟨⟨hassoc,j⟩,d,l,f,f i1⟩
private noncomputable def zz : zY 0 1 where
  toFun p :=
    let a := max 0 (1 - 2 * p.1.1)
    let d := max 0 (2 * p.1.1 - 1)
    let c := max 0 (1 - 2 * p.2.1)
    let f := max 0 (2 * p.2.1 - 1)
    ⟨(1 - a * c + (a * f + d)) / 2, by
      have b : 0 ≤ a ∧ a ≤ 1 := ⟨qp _ _, q4 qx (by linarith [p.1.2.1])⟩
      have g : 0 ≤ c ∧ c ≤ 1 := ⟨qp _ _, q4 qx (by linarith [p.2.2.1])⟩
      have i : 0 ≤ d := qp _ _
      have h : 0 ≤ f := qp _ _
      have l : a * c ≤ 1 := mul_le_one₀ b.2 g.1 g.2
      nlinarith,
     by
      rcases qv p.1.1 (1 / 2) with h1 | h1
      · have i : d = 0 := qm (by linarith)
        have b : 0 ≤ a ∧ a ≤ 1 := ⟨qp _ _, q4 qx (by linarith [p.1.2.1])⟩
        have g : 0 ≤ c := qp _ _
        have h : 0 ≤ f ∧ f ≤ 1 := ⟨qp _ _, q4 qx (by linarith [p.2.2.2])⟩
        nlinarith [zk b.1 g, mul_le_one₀ b.2 h.1 h.2]
      · have b : a = 0 := qm (by linarith)
        have i : d ≤ 1 := q4 qx (by linarith [p.1.2.2])
        rw [b]; linarith⟩
  continuous_toFun := by
    have k := qc.comp (qD (X := qI) (Y := qI))
    have j := qc.comp (qz (X := qI) (Y := qI))
    have b : Continuous (fun p : qI × qI => max (0 : qa) (1 - 2 * p.1.1)) :=
      qe.max (qe.sub (qe.mul k))
    have i : Continuous (fun p : qI × qI => max (0 : qa) (2 * p.1.1 - 1)) :=
      qe.max ((qe.mul k).sub qe)
    have g : Continuous (fun p : qI × qI => max (0 : qa) (1 - 2 * p.2.1)) :=
      qe.max (qe.sub (qe.mul j))
    have h : Continuous (fun p : qI × qI => max (0 : qa) (2 * p.2.1 - 1)) :=
      qe.max ((qe.mul j).sub qe)
    exact qi
      (((qe.sub (b.mul g)).add ((b.mul h).add i)).div_const 2) _
private theorem jZ : qK zz i0 ∧ ¬ zD zz ∧ (¬ ∃ z : qI, qA zz z) ∧
 (∀ x y : qI, 1 / 2 ≤ x.1 → zz (x, y) = x) := by
 let ab (x:qI):qa×qa:=(max 0 (1-2*x.1),max 0 (2*x.1-1))
 have a : ∀x y:qI,ab (zz (x,y)) =
  ((ab x).1*(ab y).1,(ab x).1*(ab y).2+(ab x).2):=fun x y=>by
  have j : ∀u:qI,(ab u).1=0∨(ab u).2=0:=fun u=>by
   rcases qv u.1 (1/2) with h|h
   · exact z1 (qm (by linarith))
   · exact zA (qm (by linarith))
  have d : ∀u:qI,0≤(ab u).1∧0≤(ab u).2:=fun _=>⟨qp _ _,qp _ _⟩
  have n:1-2*(zz (x,y)).1 =
   (ab x).1*(ab y).1-((ab x).1*(ab y).2+(ab x).2):=by
   dsimp[zz,ab];ring
  rcases j x with f|f
  · apply vP
    · change max 0 (1-2*(zz (x,y)).1)=_;rw[n,f];simp[max_eq_left (neg_nonpos.mpr (d x).2)]
    · change max 0 (2*(zz (x,y)).1-1)=_
      have:2*(zz (x,y)).1-1 = -(1-2*(zz (x,y)).1):=by ring
      rw[this,n,f];simp[max_eq_right (d x).2]
  · rcases j y with i|i
    · apply vP
      · change max 0 (1-2*(zz (x,y)).1)=_
        rw[n,f,i];simp[max_eq_left (neg_nonpos.mpr (mul_nonneg (d x).1 (d y).2))]
      · change max 0 (2*(zz (x,y)).1-1)=_
        have:2*(zz (x,y)).1-1 = -(1-2*(zz (x,y)).1):=by ring
        rw[this,n,f,i];simp[max_eq_right (mul_nonneg (d x).1 (d y).2)]
    · apply vP
      · change max 0 (1-2*(zz (x,y)).1)=_;rw[n,f,i];simp[max_eq_right (mul_nonneg (d x).1 (d y).1)]
      · change max 0 (2*(zz (x,y)).1-1)=_
        have:2*(zz (x,y)).1-1 = -(1-2*(zz (x,y)).1):=by ring
        rw[this,n,f,i];simp[max_eq_left (neg_nonpos.mpr (mul_nonneg (d x).1 (d y).1))]
 have b:Function.Injective ab:=fun x y h=>qb (by
  have l : ∀u:qI,u.1=(1-(ab u).1+(ab u).2)/2:=fun u=>by
   dsimp[ab];rcases qv u.1 (1/2) with hu|hu
   · rw[qf (by linarith),qm (by linarith)];ring
   · rw[qm (by linarith),qf (by linarith)];ring
  rw[l x,l y,h])
 have g : ∀x y:qI,1/2≤x.1→zz (x,y)=x:=fun x y hx=>
  b (by rw[a];have f:(ab x).1=0:=qm (by linarith);apply vP<;>simp[f])
 have hassoc : ∀x y z,zz (zz (x,y),z) =zz (x,zz (y,z)):=fun x y z=>
  b (by simp only[a];apply vP<;>ring)
 have m : ∀x,zz (i0,x)=x∧zz (x,i0)=x:=fun x=> ⟨b (by rw[a];simp[ab,i0]),
  b (by rw[a];simp[ab,i0])⟩
 let c:qI:=⟨1/2,by norm_num,by norm_num⟩;have o : ¬zD zz:=fun hc=>by
  have h:=qq qn (hc c i1);rw[g c i1 (qE _),g i1 c (by dsimp[i1];norm_num)] at h
  dsimp[c,i1] at h;norm_num at h
 have k : ¬ ∃z:qI,qA zz z:=by
  rintro⟨z,hz⟩;have p:=(hz c).2;rw[g c z (qE _)] at p
  have q:=(hz i1).2;rw[g i1 z (by dsimp[i1];norm_num)] at q;have:=qq qn (p.trans q.symm)
  dsimp[c,i1] at this;norm_num at this
 exact⟨⟨hassoc,m⟩,o,k,g⟩
private def x7 {a b : qa} (d c : zY a b) (z u : qd a b) : Prop :=
 qK d z∧zD d∧qK c u ∧
 (∀x y w,c (x,d (y,w))=d (c (x,y),c (x,w))) ∧
 (∀x y w,c (d (x,y),w)=d (c (x,w),c (y,w)))
private def xd {a b : qa} (d c : zY a b) (z u : qd a b) : Prop :=
 x7 d c z u∧qA c z
private theorem xZ {b a d g : qa} (φ : qd b a ≃ₜ qd d g)
 {f c : zY b a} {z u : qd b a} (h : x7 f c z u) : x7 (qk φ f) (qk φ c) (φ z) (φ u) := by
 obtain⟨l,k,m,j,i⟩:=h;refine⟨qG φ l,xj φ k,qG φ m,fun x y w=> ?_,fun x y w=> ?_⟩
 · simp[qk,j]
 · simp[qk,i]
private theorem jc {b a d g : qa} (φ : qd b a ≃ₜ qd d g)
 {f c : zY b a} {z u : qd b a} (h : xd f c z u) : xd (qk φ f) (qk φ c) (φ z) (φ u) :=
 ⟨xZ φ h.1,zj φ h.2⟩
private theorem vp {a b : qa} (c : a < b) {r o : zY a b} {z u : qd a b} (h : xd r o z u) :
 (((z : qa) = a ∧ (u : qa) = b) ∨ ((z : qa) = b ∧ (u : qa) = a)) ∧ zD o := by
 obtain⟨⟨ha,_,hm,_,_⟩,hz⟩:=h;have m:(z:qa)≠(u:qa):=fun q=>by
  have d:z=u:=qb q;let s:qd a b:=⟨a,qE a,c.le⟩;let v:qd a b:=⟨b,c.le,qE b⟩
  have w:s=z:=by rw[←(hm.2 s).1,←d,(hz s).1]
  have t:v=z:=by rw[←(hm.2 v).1,←d,(hz v).1]
  exact c.ne (qq qn (w.trans t.symm))
 have k:((z:qa)=a∧(u:qa)=b)∨((z:qa)=b∧(u:qa)=a):=by
  rcases z2 ha with g|i <;>
   rcases z2 hm with f|j
  · exact(m (g.trans f.symm)).elim
  · exact zA ⟨g,j⟩
  · exact z1 ⟨i,f⟩
  · exact(m (i.trans j.symm)).elim
 refine⟨k,?_⟩
 let φ:=zg c;rcases k with ⟨g,j⟩|⟨i,f⟩
 · have d:φ z=i0:=(qq φ (qb g)).trans (xg c)
   have l:φ u=i1:=(qq φ (qb j)).trans (z9 c);have p:=vU (l▸qG φ hm) (d▸zj φ hz)
   simpa[zn] using xj φ.symm p
 · let n:=φ.trans qL
   have d:n z=i0:=by
    change qL (φ z)=i0;rw[show z=⟨b,c.le,qE b⟩ from qb i,z9 c,xS]
   have l:n u=i1:=by
    change qL (φ u)=i1;rw[show u=⟨a,qE a,c.le⟩ from qb f,xg c,xR]
   have p:=vU (l▸qG n hm) (d▸zj n hz);simpa[zn] using xj n.symm p
private theorem Qa {a b : qa} (g : a < b) {c f : zY a b} {z u : qd a b}
    (h : x7 c f z u) (d : ∀ x, ∃ y, c (x, y) = z) : False :=
  j5 g c z h.1 fun x =>
    let ⟨y, i⟩ := d x; ⟨y, i, (h.2.1 y x).trans i⟩
private structure jf where
  z : qI
  e : qI
  hz_pos : 0 < z.1
  hze : z.1 ≤ e.1
  theta : C(qd (0 : qa) z.1, qd z.1 1)
  htheta_anti : ∀ x y : qd (0 : qa) z.1, x.1 ≤ y.1 → (theta y).1 ≤ (theta x).1
  htheta_zero : (theta ⟨0, qE 0, hz_pos.le⟩).1 = 1
  htheta_z : (theta ⟨z.1, hz_pos.le, qE z.1⟩).1 = z.1
  tSub : zY 0 z.1
  htSub_mon : qK tSub ⟨z.1, hz_pos.le, qE z.1⟩
  htSub_abs : qA tSub ⟨0, qE 0, hz_pos.le⟩
private def xc (z : qI) (r : qa) : qd (0 : qa) z.1 :=
 ⟨max 0 (min z.1 r),qp _ _,q4 z.2.1 (ql _ _)⟩
private theorem jT (z : qI) : Continuous (xc z) :=
 qi (qe.max (qe.min zP)) _
private theorem qC (z : qI) {x : qI} (a : x.1 ≤ z.1) : xc z x.1 = ⟨x.1, x.2.1, a⟩ :=
 qb (by simp[xc,min_eq_right a,max_eq_right x.2.1])
private theorem jt (z : qI) {x : qI} (a : z.1 ≤ x.1) : xc z x.1 = ⟨z.1, z.2.1, qE z.1⟩ :=
 qb (by simp[xc,min_eq_left a,max_eq_right z.2.1])
private noncomputable def q2 (D : jf) (x y : qI) : qa :=
  if x.1 ≤ D.z.1 then
    if y.1 ≤ D.z.1 then max x.1 y.1 else min y.1 (D.theta (xc D.z x.1)).1
  else
    if y.1 ≤ D.z.1 then min x.1 (D.theta (xc D.z y.1)).1 else min D.e.1 (min x.1 y.1)
private theorem qj (D : jf) (x y : qI) : (x.1 ≤ D.z.1 → y.1 ≤ D.z.1 → q2 D x y = max x.1 y.1) ∧
 (x.1 ≤ D.z.1 → D.z.1 ≤ y.1 → q2 D x y = min y.1 (D.theta (xc D.z x.1)).1) ∧
 (D.z.1 ≤ x.1 → y.1 ≤ D.z.1 → q2 D x y = min x.1 (D.theta (xc D.z y.1)).1) ∧
 (D.z.1 ≤ x.1 → D.z.1 ≤ y.1 → q2 D x y = min D.e.1 (min x.1 y.1)) := by
 have f:(D.theta ⟨D.z.1,D.z.2.1,qE D.z.1⟩).1=D.z.1:=D.htheta_z
 refine⟨fun hx hy=>by simp[q2,hx,hy],
  fun hx hy=> ?_,fun hx hy=> ?_,fun hx hy=> ?_⟩
 · dsimp[q2];rw[qO hx];split_ifs with a
   · have c:y.1=D.z.1:=qZ a hy;rw[c,qf hx,qo (D.theta _).2.1]
   · rfl
 · dsimp only[q2]
   by_cases b:x.1≤D.z.1
   · rw[qO b,qO hy]
     have d:x.1=D.z.1:=qZ b hx;rw[d,qm hy,qo (D.theta _).2.1]
   · rw[zL b,qO hy]
 · dsimp only[q2]
   by_cases b:x.1≤D.z.1
   · rw[qO b]
     have d:x.1=D.z.1:=qZ b hx;by_cases a:y.1≤D.z.1
     · rw[qO a]
       have c:y.1=D.z.1:=qZ a hy;rw[d,c,vQ,jw,qh D.hze]
     · rw[zL a,jt D.z hx,f,d,qh hy,qo hy,qh D.hze]
   · rw[zL b]
     by_cases a:y.1≤D.z.1
     · rw[qO a]
       have c:y.1=D.z.1:=qZ a hy;rw[jt D.z hy,f,c,qh hx,qh D.hze]
     · rw[zL a]
private noncomputable def vn (D : jf) : zY 0 1 where
  toFun p := ⟨q2 D p.1 p.2, by
    dsimp [q2]; split_ifs
    · exact z4 p.1.2.1
    · exact ze p.2.2.1 (D.z.2.1.trans (D.theta _).2.1)
    · exact ze p.1.2.1 (D.z.2.1.trans (D.theta _).2.1)
    · exact ze D.e.2.1 (ze p.1.2.1 p.2.2.1),
   by
    dsimp [q2]; split_ifs
    · exact q4 p.1.2.2 p.2.2.2
    · exact qu p.2.2.2
    · exact qu p.1.2.2
    · exact qu D.e.2.2⟩
  continuous_toFun := by
    refine qi ?_ _
    have o : Continuous (fun p : qI × qI => p.1.1) :=
      qc.comp qD
    have r : Continuous (fun p : qI × qI => p.2.1) :=
      qc.comp qz
    have F : Continuous (fun p : qI × qI => (D.theta (xc D.z p.1.1)).1) :=
      qc.comp (D.theta.continuous.comp ((jT D.z).comp o))
    have E : Continuous (fun p : qI × qI => (D.theta (xc D.z p.2.1)).1) :=
      qc.comp (D.theta.continuous.comp ((jT D.z).comp r))
    have B : zd (fun p : qI × qI => q2 D p.1 p.2)
        {p | p.1.1 ≤ D.z.1} := by
      have G : zI {p : qI × qI | p.1.1 ≤ D.z.1 ∧ p.2.1 ≤ D.z.1} :=
        (isClosed_le o qe).inter (isClosed_le r qe)
      have H : zI {p : qI × qI | p.1.1 ≤ D.z.1 ∧ D.z.1 ≤ p.2.1} :=
        (isClosed_le o qe).inter (isClosed_le qe r)
      have A : zd (fun p : qI × qI => q2 D p.1 p.2)
          {p | p.1.1 ≤ D.z.1 ∧ p.2.1 ≤ D.z.1} :=
        (o.max r).continuousOn.congr fun p j => (qj D p.1 p.2).1 j.1 j.2
      have x : zd (fun p : qI × qI => q2 D p.1 p.2)
          {p | p.1.1 ≤ D.z.1 ∧ D.z.1 ≤ p.2.1} :=
        (r.min F).continuousOn.congr fun p j => (qj D p.1 p.2).2.1 j.1 j.2
      intro p j
      rw [ContinuousWithinAt, vB]; intro n g
      rcases vC p.2.1 D.z.1 with l | k | m
      · obtain ⟨c, b, i⟩ := z8.mp (A p ⟨j, l.le⟩) n g
        refine ⟨min c (D.z.1 - p.2.1), vA b (zH.mpr l), fun q hq hd =>
          i ⟨hq, by
            have : |q.2.1 - p.2.1| < D.z.1 - p.2.1 :=
              ((zT _ _).trans_lt hd).trans_le (qR _ _)
            linarith [(jr.mp this).2]⟩ (hd.trans_le (ql _ _))⟩
      · obtain ⟨c, b, i⟩ := z8.mp (A p ⟨j, k.le⟩) n g
        obtain ⟨d, a, f⟩ := z8.mp (x p ⟨j, k.ge⟩) n g
        refine ⟨min c d, vA b a, fun q hq hd => ?_⟩
        rcases qv q.2.1 D.z.1 with t | s
        · exact i ⟨hq, t⟩ (hd.trans_le (ql _ _))
        · exact f ⟨hq, s⟩ (hd.trans_le (qR _ _))
      · obtain ⟨d, a, f⟩ := z8.mp (x p ⟨j, m.le⟩) n g
        refine ⟨min d (p.2.1 - D.z.1), vA a (zH.mpr m), fun q hq hd =>
          f ⟨hq, by
            have : |q.2.1 - p.2.1| < p.2.1 - D.z.1 :=
              ((zT _ _).trans_lt hd).trans_le (qR _ _)
            linarith [(jr.mp this).1]⟩ (hd.trans_le (ql _ _))⟩
    have w : zd (fun p : qI × qI => q2 D p.1 p.2)
        {p | D.z.1 ≤ p.1.1} := by
      have y : zd (fun p : qI × qI => q2 D p.1 p.2)
          {p | D.z.1 ≤ p.1.1 ∧ p.2.1 ≤ D.z.1} :=
        (o.min E).continuousOn.congr fun p j => (qj D p.1 p.2).2.2.1 j.1 j.2
      have v : zd (fun p : qI × qI => q2 D p.1 p.2)
          {p | D.z.1 ≤ p.1.1 ∧ D.z.1 ≤ p.2.1} :=
        (qe.min (o.min r)).continuousOn.congr
          fun p j => (qj D p.1 p.2).2.2.2 j.1 j.2
      intro p j
      rw [ContinuousWithinAt, vB]; intro n g
      rcases vC p.2.1 D.z.1 with l | k | m
      · obtain ⟨c, b, i⟩ := z8.mp (y p ⟨j, l.le⟩) n g
        refine ⟨min c (D.z.1 - p.2.1), vA b (zH.mpr l), fun q hq hd =>
          i ⟨hq, by
            have : |q.2.1 - p.2.1| < D.z.1 - p.2.1 :=
              ((zT _ _).trans_lt hd).trans_le (qR _ _)
            linarith [(jr.mp this).2]⟩ (hd.trans_le (ql _ _))⟩
      · obtain ⟨c, b, i⟩ := z8.mp (y p ⟨j, k.le⟩) n g
        obtain ⟨d, a, f⟩ := z8.mp (v p ⟨j, k.ge⟩) n g
        refine ⟨min c d, vA b a, fun q hq hd => ?_⟩
        rcases qv q.2.1 D.z.1 with t | s
        · exact i ⟨hq, t⟩ (hd.trans_le (ql _ _))
        · exact f ⟨hq, s⟩ (hd.trans_le (qR _ _))
      · obtain ⟨d, a, f⟩ := z8.mp (v p ⟨j, m.le⟩) n g
        refine ⟨min d (p.2.1 - D.z.1), vA a (zH.mpr m), fun q hq hd =>
          f ⟨hq, by
            have : |q.2.1 - p.2.1| < p.2.1 - D.z.1 :=
              ((zT _ _).trans_lt hd).trans_le (qR _ _)
            linarith [(jr.mp this).1]⟩ (hd.trans_le (ql _ _))⟩
    rw [zF]; intro p
    rw [ContinuousAt, q7]; intro n g
    rcases vC p.1.1 D.z.1 with l | k | m
    · obtain ⟨C, u, h⟩ := z8.mp (B p l.le) n g
      refine vc.mpr ⟨min C (D.z.1 - p.1.1),
        vA u (zH.mpr l), fun q hd => h (by
          change q.1.1 ≤ D.z.1
          have : |q.1.1 - p.1.1| < D.z.1 - p.1.1 :=
            ((qp _ _).trans_lt hd).trans_le (qR _ _)
          linarith [(jr.mp this).2]) (hd.trans_le (ql _ _))⟩
    · obtain ⟨c, b, i⟩ := z8.mp (B p k.le) n g
      obtain ⟨d, a, f⟩ := z8.mp (w p k.ge) n g
      refine vc.mpr ⟨min c d, vA b a, fun q hd => ?_⟩
      rcases qv q.1.1 D.z.1 with t | s
      · exact i t (hd.trans_le (ql _ _))
      · exact f s (hd.trans_le (qR _ _))
    · obtain ⟨C, u, h⟩ := z8.mp (w p m.le) n g
      refine vc.mpr ⟨min C (p.1.1 - D.z.1),
        vA u (zH.mpr m), fun q hd => h (by
          change D.z.1 ≤ q.1.1
          have : |q.1.1 - p.1.1| < p.1.1 - D.z.1 :=
            ((qp _ _).trans_lt hd).trans_le (qR _ _)
          linarith [(jr.mp this).1]) (hd.trans_le (ql _ _))⟩
private noncomputable def vh (D : jf) : zY 0 1 where
  toFun p :=
    let v := if p.1.1 ≤ D.z.1 ∧ p.2.1 ≤ D.z.1 then
        (D.tSub (xc D.z p.1.1, xc D.z p.2.1)).1
      else min p.1.1 p.2.1
    ⟨v, by
      dsimp [v]; split_ifs
      · exact (D.tSub _).2.1
      · exact ze p.1.2.1 p.2.2.1,
     by
      dsimp [v]; split_ifs
      · exact (D.tSub _).2.2.trans D.z.2.2
      · exact qu p.1.2.2⟩
  continuous_toFun := by
    let f (p : qI × qI) : qa :=
      if p.1.1 ≤ D.z.1 ∧ p.2.1 ≤ D.z.1 then (D.tSub (xc D.z p.1.1, xc D.z p.2.1)).1
      else min p.1.1 p.2.1
    have a : Continuous (fun p : qI × qI => p.1.1) :=
      qc.comp qD
    have c : Continuous (fun p : qI × qI => p.2.1) :=
      qc.comp qz
    have g : Continuous (fun p : qI × qI =>
        (D.tSub (xc D.z p.1.1, xc D.z p.2.1)).1) :=
      qc.comp (D.tSub.continuous.comp
        (((jT D.z).comp a).prodMk ((jT D.z).comp c)))
    have m : Continuous (fun p : qI × qI => min p.1.1 p.2.1) := a.min c
    have j : Continuous (fun p : qI × qI => max p.1.1 p.2.1) := a.max c
    have i : ∀ p : qI × qI, max p.1.1 p.2.1 = D.z.1 →
        (D.tSub (xc D.z p.1.1, xc D.z p.2.1)).1 = min p.1.1 p.2.1 := fun p hp => by
      have l := max_le_iff.mp hp.le
      rcases max_choice p.1.1 p.2.1 with h | h
      · have w : p.1.1 = D.z.1 := h.symm.trans hp
        rw [jt D.z w.ge, (D.htSub_mon.2 _).1, qC D.z l.2]
        exact (qh (by linarith : p.2.1 ≤ p.1.1)).symm
      · have A : p.2.1 = D.z.1 := h.symm.trans hp
        rw [jt D.z A.ge, (D.htSub_mon.2 _).2, qC D.z l.1]
        exact (qo (by linarith : p.1.1 ≤ p.2.1)).symm
    refine qi (zF.mpr fun p => ?_) _
    rcases vC (max p.1.1 p.2.1) D.z.1 with n | b | s
    · exact (g.continuousAt (x := p)).congr
        ((j.continuousAt.eventually (je n)).mono fun q (o : max q.1.1 q.2.1 < D.z.1) => by
          dsimp [f]; rw [qO (max_le_iff.mp o.le)])
    · rw [ContinuousAt, q7]; intro t k
      have r : f p = min p.1.1 p.2.1 := by
        dsimp [f]; rw [qO (max_le_iff.mp b.le), i p b]
      have y := (q7.mp (g.continuousAt (x := p))) t k
      have B := (q7.mp (m.continuousAt (x := p))) t k
      refine (y.and B).mono fun q ⟨d, u⟩ => ?_
      change dist (f q) (f p) < t; rw [r]
      dsimp only [f]; split_ifs
      · dsimp only at d; rwa [i p b] at d
      · exact u
    · exact (m.continuousAt (x := p)).congr
        ((j.continuousAt.eventually (v1 s)).mono fun q (o : D.z.1 < max q.1.1 q.2.1) => by
          dsimp [f]; rw [zL (fun h => o.not_ge (q4 h.1 h.2))])
private theorem Qb (D : jf) : zD D.tSub ∧
 (∀ u v : qd (0 : qa) D.z.1, (D.tSub (u, v)).1 ≤ min u.1 v.1) ∧
 (∀ u a b : qd (0 : qa) D.z.1, a.1 ≤ b.1 → (D.tSub (u, a)).1 ≤ (D.tSub (u, b)).1) := by
 let h:=zg D.hz_pos;have i:qK (qk h D.tSub) i1:=z9 D.hz_pos▸qG h D.htSub_mon
 have g:qA (qk h D.tSub) i0:=xg D.hz_pos▸zj h D.htSub_abs;have j:zD D.tSub:=by
  simpa[zn] using xj h.symm (vU i g)
 obtain⟨f,d,_⟩:=zU i g;refine⟨j,fun u v=> ?_,fun u a b hv=> ?_⟩
 · have c:=f (h u) (h v)
   simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,h,zg,sub_zero] at c
   exact ze ((x3 D.hz_pos).mp (c.trans (ql _ _))) ((x3 D.hz_pos).mp (c.trans (qR _ _)))
 · have c:=d (h u) (h a) (h b) (by
    simp only[h,zg,Homeomorph.homeomorph_mk_coe,sub_zero]
    exact zf hv D.hz_pos.le)
   simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,h,zg,sub_zero] at c
   exact(x3 D.hz_pos).mp c
private theorem zO (D : jf) : xd (vn D) (vh D) i0 i1 ∧ zD (vh D) ∧
 qA (vn D) D.z ∧ vn D (i1, i1) = D.e ∧ (∀ x : qd (0 : qa) D.z.1,
 (vn D (⟨x.1, x.2.1, x.2.2.trans D.z.2.2⟩, i1)).1 = (D.theta x).1) ∧ (∀ x y : qd (0 : qa) D.z.1,
 (vh D (⟨x.1, x.2.1, x.2.2.trans D.z.2.2⟩,
 ⟨y.1, y.2.1, y.2.2.trans D.z.2.2⟩)).1 = (D.tSub (x, y)).1) := by
 obtain⟨F,O,v⟩:=Qb D;let j:=vn D;let g:=vh D
 have n:zD j:=fun x y=>qb (by
  rcases qv x.1 D.z.1 with f|f<;>rcases qv y.1 D.z.1 with hy|hy
  · change q2 D x y=q2 D y x;rw[(qj D x y).1 f hy,(qj D y x).1 hy f,kc]
  · change q2 D x y=q2 D y x;rw[(qj D x y).2.1 f hy,(qj D y x).2.2.1 hy f]
  · change q2 D x y=q2 D y x;rw[(qj D x y).2.2.1 f hy,(qj D y x).2.1 hy f]
  · change q2 D x y=q2 D y x
    rw[(qj D x y).2.2.2 f hy,(qj D y x).2.2.2 hy f,jv x.1 y.1])
 have E : ∀x:qI,j (i0,x)=x∧j (x,i0)=x:=fun x=>by
  have A:j (i0,x)=x:=qb (by
   change q2 D i0 x=x.1;rcases qv x.1 D.z.1 with f|f
   · rw[(qj D i0 x).1 D.z.2.1 f];exact qf x.2.1
   · rw[(qj D i0 x).2.1 D.z.2.1 f,qC D.z D.z.2.1]
     change min x.1 (D.theta ⟨0,qE 0,D.hz_pos.le⟩).1=x.1
     rw[D.htheta_zero];exact qo x.2.2)
  exact⟨A,(n x i0).trans A⟩
 have q : ∀a b:qI,a.1≤D.z.1→b.1≤D.z.1 →(D.theta (xc D.z (max a.1 b.1))).1 =
  min (D.theta (xc D.z a.1)).1 (D.theta (xc D.z b.1)).1:=fun a b ha hb=>by
  rcases qv a.1 b.1 with h|h
  · rw[qf h,qh (D.htheta_anti _ _ (by
     rw[qC D.z ha,qC D.z hb];exact h))]
  · rw[qm h,qo (D.htheta_anti _ _ (by
     rw[qC D.z hb,qC D.z ha];exact h))]
 have i : ∀a b:qI,D.z.1≤b.1→D.z.1≤(j (a,b)).1:=fun a b hb=>by
  change D.z.1≤q2 D a b;rcases qv a.1 D.z.1 with ha|ha
  · rw[(qj D a b).2.1 ha hb];exact ze hb (D.theta _).2.1
  · rw[(qj D a b).2.2.2 ha hb];exact ze D.hze (ze ha hb)
 have G : ∀x y w:qI,j (j (x,y),w)=j (x,j (y,w)):=fun x y w=>by
  apply qb
  change q2 D (j (x,y)) w=q2 D x (j (y,w));rcases qv x.1 D.z.1 with f|f <;>
   rcases qv y.1 D.z.1 with hy|hy <;>
   rcases qv w.1 D.z.1 with hw|hw
  · have m:(j (x,y)).1≤D.z.1:=by
     change q2 D x y≤D.z.1;rw[(qj D x y).1 f hy];exact q4 f hy
    have k:(j (y,w)).1≤D.z.1:=by
     change q2 D y w≤D.z.1;rw[(qj D y w).1 hy hw];exact q4 hy hw
    rw[(qj D _ w).1 m hw,(qj D x _).1 f k];change max (q2 D x y) w.1=max x.1 (q2 D y w)
    rw[(qj D x y).1 f hy,(qj D y w).1 hy hw,xs]
  · have m:(j (x,y)).1≤D.z.1:=by
     change q2 D x y≤D.z.1;rw[(qj D x y).1 f hy];exact q4 f hy
    have k:D.z.1≤(j (y,w)).1:=i y w hw;rw[(qj D _ w).2.1 m hw,(qj D x _).2.1 f k]
    change min w.1 (D.theta (xc D.z (q2 D x y))).1 =min (q2 D y w) (D.theta (xc D.z x.1)).1
    rw[(qj D x y).1 f hy,(qj D y w).2.1 hy hw,q x y f hy,xq,jv (D.theta (xc D.z x.1)).1]
  · have m:D.z.1≤(j (x,y)).1:=i x y hy
    have k:D.z.1≤(j (y,w)).1:=by rw[n y w];exact i w y hy
    rw[(qj D _ w).2.2.1 m hw,(qj D x _).2.1 f k]
    change min (q2 D x y) (D.theta (xc D.z w.1)).1 =min (q2 D y w) (D.theta (xc D.z x.1)).1
    rw[(qj D x y).2.1 f hy,(qj D y w).2.2.1 hy hw,xq,xq,jv (D.theta (xc D.z x.1)).1]
  · have m:D.z.1≤(j (x,y)).1:=i x y hy
    have k:D.z.1≤(j (y,w)).1:=i y w hw;rw[(qj D _ w).2.2.2 m hw,(qj D x _).2.1 f k]
    change min D.e.1 (min (q2 D x y) w.1) =min (q2 D y w) (D.theta (xc D.z x.1)).1
    rw[(qj D x y).2.1 f hy,(qj D y w).2.2.2 hy hw];simp only[min_assoc,min_comm,min_left_comm]
  · have m:D.z.1≤(j (x,y)).1:=by rw[n x y];exact i y x f
    have k:(j (y,w)).1≤D.z.1:=by
     change q2 D y w≤D.z.1;rw[(qj D y w).1 hy hw];exact q4 hy hw
    rw[(qj D _ w).2.2.1 m hw,(qj D x _).2.2.1 f k]
    change min (q2 D x y) (D.theta (xc D.z w.1)).1 =min x.1 (D.theta (xc D.z (q2 D y w))).1
    rw[(qj D x y).2.2.1 f hy,(qj D y w).1 hy hw,q y w hy hw,xq]
  · have m:D.z.1≤(j (x,y)).1:=by rw[n x y];exact i y x f
    have k:D.z.1≤(j (y,w)).1:=i y w hw;rw[(qj D _ w).2.2.2 m hw,(qj D x _).2.2.2 f k]
    change min D.e.1 (min (q2 D x y) w.1)=min D.e.1 (min x.1 (q2 D y w))
    rw[(qj D x y).2.2.1 f hy,(qj D y w).2.1 hy hw];simp only[min_left_comm,min_comm]
  · have m:D.z.1≤(j (x,y)).1:=i x y hy
    have k:D.z.1≤(j (y,w)).1:=by rw[n y w];exact i w y hy
    rw[(qj D _ w).2.2.1 m hw,(qj D x _).2.2.2 f k]
    change min (q2 D x y) (D.theta (xc D.z w.1)).1 =min D.e.1 (min x.1 (q2 D y w))
    rw[(qj D x y).2.2.2 f hy,(qj D y w).2.2.1 hy hw];simp only[min_assoc]
  · have m:D.z.1≤(j (x,y)).1:=i x y hy
    have k:D.z.1≤(j (y,w)).1:=i y w hw;rw[(qj D _ w).2.2.2 m hw,(qj D x _).2.2.2 f k]
    change min D.e.1 (min (q2 D x y) w.1)=min D.e.1 (min x.1 (q2 D y w))
    rw[(qj D x y).2.2.2 f hy,(qj D y w).2.2.2 hy hw]
    have : ∀a b c:qa,min a (min (min a b) c)=min a (min b c):=fun a b c=>by
     rw[←xq a (min a b) c,←xq a a b,jw,xq]
    rw[this,min_left_comm x.1 D.e.1,←xq D.e.1 D.e.1,jw,xq]
 have d : ∀x y:qI,(x.1≤D.z.1→y.1≤D.z.1 →(g (x,y)).1=(D.tSub (xc D.z x.1,xc D.z y.1)).1) ∧
  (D.z.1≤x.1∨D.z.1≤y.1→(g (x,y)).1=min x.1 y.1):=fun x y=>by
  refine⟨fun f hy=>by dsimp[g,vh];rw[qO ⟨f,hy⟩],fun R=> ?_⟩;dsimp[g,vh];split_ifs with h
  · rcases R with f|hy
    · have X:x.1=D.z.1:=qZ h.1 f
      rw[jt D.z f,(D.htSub_mon.2 _).1,qC D.z h.2];exact(qh (by linarith:y.1≤x.1)).symm
    · have W:y.1=D.z.1:=qZ h.2 hy
      rw[jt D.z hy,(D.htSub_mon.2 _).2,qC D.z h.1];exact(qo (by linarith:x.1≤y.1)).symm
  · rfl
 have p:zD g:=fun x y=>qb (by
  by_cases P:x.1≤D.z.1∧y.1≤D.z.1
  · rw[(d x y).1 P.1 P.2,(d y x).1 P.2 P.1,F]
  · have V:D.z.1≤x.1∨D.z.1≤y.1:=by
     by_cases f:x.1≤D.z.1
     · exact z1 (v8 fun hy=>P ⟨f,hy⟩)
     · exact zA (v8 f)
    rw[(d x y).2 V,(d y x).2 V.symm,jv])
 have H : ∀x:qI,g (i1,x)=x∧g (x,i1)=x:=fun x=>by
  have A:g (i1,x)=x:=qb (by
   rw[(d i1 x).2 (zA D.z.2.2)];exact qh x.2.2)
  exact⟨A,(p x i1).trans A⟩
 have C:qA g i0:=fun x=>by
  have A:g (i0,x)=i0:=qb (by
   rcases qv x.1 D.z.1 with f|f
   · rw[(d i0 x).1 D.z.2.1 f,qC D.z D.z.2.1];exact qq qn (D.htSub_abs _).1
   · rw[(d i0 x).2 (z1 f)];exact qo x.2.1)
  exact⟨A,(p x i0).trans A⟩
 have l : ∀x y:qI,x.1≤D.z.1→(g (x,y)).1≤x.1:=fun x y f=>by
  rcases qv y.1 D.z.1 with hy|hy
  · rw[(d x y).1 f hy];exact(O _ _).trans ((ql _ _).trans (by rw[qC D.z f]))
  · rw[(d x y).2 (z1 hy)];exact ql _ _
 have I : ∀x y w:qI,g (g (x,y),w)=g (x,g (y,w)):=fun x y w=>by
  apply qb
  rcases qv x.1 D.z.1 with f|f <;>
   rcases qv y.1 D.z.1 with hy|hy <;>
   rcases qv w.1 D.z.1 with hw|hw
  · have m:(g (x,y)).1≤D.z.1:=(l x y f).trans f
    have k:(g (y,w)).1≤D.z.1:=(l y w hy).trans hy;rw[(d _ w).1 m hw,(d x _).1 f k]
    have N:xc D.z (g (x,y)).1=D.tSub (xc D.z x.1,xc D.z y.1):=qb (by rw[qC D.z m,(d x y).1 f hy])
    have M:xc D.z (g (y,w)).1=D.tSub (xc D.z y.1,xc D.z w.1):=qb (by rw[qC D.z k,(d y w).1 hy hw])
    rw[N,M,D.htSub_mon.1]
  · have m:=(l x y f).trans f
    have s:g (y,w)=y:=qb (((d y w).2 (z1 hw)).trans (qo (hy.trans hw)))
    rw[(d _ w).2 (z1 hw),qo (m.trans hw),s]
  · have o:g (x,y)=x:=qb
     (((d x y).2 (z1 hy)).trans (qo (f.trans hy)))
    have s:g (y,w)=w:=qb (((d y w).2 (zA hy)).trans (qh (hw.trans hy)));rw[o,s]
  · have o:g (x,y)=x:=qb
     (((d x y).2 (z1 hy)).trans (qo (f.trans hy)))
    have k:D.z.1≤(g (y,w)).1:=by
     rw[(d y w).2 (zA hy)];exact ze hy hw
    rw[o,(d x w).2 (z1 hw),qo (f.trans hw),(d x _).2 (z1 k),qo (f.trans k)]
  · have o:g (x,y)=y:=qb
     (((d x y).2 (zA f)).trans (qh (hy.trans f)))
    have k:=(l y w hy).trans hy;rw[o,(d x _).2 (zA f),qh (k.trans f)]
  · have o:g (x,y)=y:=qb
     (((d x y).2 (zA f)).trans (qh (hy.trans f)))
    have s:g (y,w)=y:=qb (((d y w).2 (z1 hw)).trans (qo (hy.trans hw)));rw[o,s,o]
  · have s:g (y,w)=w:=qb
     (((d y w).2 (zA hy)).trans (qh (hw.trans hy)))
    have m:D.z.1≤(g (x,y)).1:=by
     rw[(d x y).2 (zA f)];exact ze f hy
    rw[s,(d _ w).2 (zA m),qh (hw.trans m),(d x w).2 (zA f),qh (hw.trans f)]
  · have m:D.z.1≤(g (x,y)).1:=by
     rw[(d x y).2 (zA f)];exact ze f hy
    have k:D.z.1≤(g (y,w)).1:=by
     rw[(d y w).2 (zA hy)];exact ze hy hw
    rw[(d _ w).2 (zA m),(d x y).2 (zA f),(d x _).2 (zA f),(d y w).2 (zA hy),xq]
 have K : ∀x y w:qI,g (x,j (y,w))=j (g (x,y),g (x,w)):=by
  intro x y w;apply qb
  rcases qv x.1 D.z.1 with f|f
  · rcases qv y.1 D.z.1 with hy|hy<;>rcases qv w.1 D.z.1 with hw|hw
    · have k:(j (y,w)).1≤D.z.1:=by
       change q2 D y w≤D.z.1;rw[(qj D y w).1 hy hw];exact q4 hy hw
      have o:=(l x y f).trans f;have r:=(l x w f).trans f
      change (g (x,j (y,w))).1=q2 D (g (x,y)) (g (x,w))
      rw[(qj D _ _).1 o r,(d x _).1 f k,(d x y).1 f hy,(d x w).1 f hw];rcases qv y.1 w.1 with s|L
      · have U:xc D.z (j (y,w)).1=xc D.z w.1:=qb (by
         rw[qC D.z k,qC D.z hw];change q2 D y w=w.1
         rw[(qj D y w).1 hy hw,qf s])
        rw[U,qf (v _ _ _ (by
         rw[qC D.z hy,qC D.z hw];exact s))]
      · have T:xc D.z (j (y,w)).1=xc D.z y.1:=qb (by
         rw[qC D.z k,qC D.z hy];change q2 D y w=y.1
         rw[(qj D y w).1 hy hw,qm L])
        rw[T,qm (v _ _ _ (by
         rw[qC D.z hw,qC D.z hy];exact L))]
    · have k:=i y w hw
      have r:g (x,w)=x:=qb (((d x w).2 (z1 hw)).trans (qo (f.trans hw)));have o:=l x y f
      rw[(d x _).2 (z1 k),qo (f.trans k),r];change x.1=q2 D (g (x,y)) x
      rw[(qj D _ x).1 (o.trans f) f,qf o]
    · have k:D.z.1≤(j (y,w)).1:=by rw[n y w];exact i w y hy
      have o:g (x,y)=x:=qb (((d x y).2 (z1 hy)).trans (qo (f.trans hy)));have r:=l x w f
      rw[(d x _).2 (z1 k),qo (f.trans k),o];change x.1=q2 D x (g (x,w))
      rw[(qj D x _).1 f (r.trans f),qm r]
    · have k:=i y w hw
      have o:g (x,y)=x:=qb (((d x y).2 (z1 hy)).trans (qo (f.trans hy)))
      have r:g (x,w)=x:=qb (((d x w).2 (z1 hw)).trans (qo (f.trans hw)))
      rw[(d x _).2 (z1 k),qo (f.trans k),o,r];change x.1=q2 D x x;rw[(qj D x x).1 f f,vQ]
  · rcases qv y.1 D.z.1 with hy|hy<;>rcases qv w.1 D.z.1 with hw|hw
    · have k:(j (y,w)).1≤D.z.1:=by
       change q2 D y w≤D.z.1;rw[(qj D y w).1 hy hw];exact q4 hy hw
      have o:g (x,y)=y:=qb (((d x y).2 (zA f)).trans (qh (hy.trans f)))
      have r:g (x,w)=w:=qb (((d x w).2 (zA f)).trans (qh (hw.trans f)))
      rw[(d x _).2 (zA f),qh (k.trans f),o,r]
    · have o:g (x,y)=y:=qb
       (((d x y).2 (zA f)).trans (qh (hy.trans f)))
      have u:D.z.1≤(g (x,w)).1:=by
       rw[(d x w).2 (zA f)];exact ze f hw
      rw[(d x _).2 (zA f),o];change min x.1 (q2 D y w)=q2 D y (g (x,w))
      rw[(qj D y w).2.1 hy hw,(qj D y _).2.1 hy u,(d x w).2 (zA f),xq]
    · have r:g (x,w)=w:=qb
       (((d x w).2 (zA f)).trans (qh (hw.trans f)))
      have t:D.z.1≤(g (x,y)).1:=by
       rw[(d x y).2 (zA f)];exact ze f hy
      rw[(d x _).2 (zA f),r];change min x.1 (q2 D y w)=q2 D (g (x,y)) w
      rw[(qj D y w).2.2.1 hy hw,(qj D _ w).2.2.1 t hw,(d x y).2 (zA f),xq]
    · have t:D.z.1≤(g (x,y)).1:=by
       rw[(d x y).2 (zA f)];exact ze f hy
      have u:D.z.1≤(g (x,w)).1:=by
       rw[(d x w).2 (zA f)];exact ze f hw
      rw[(d x _).2 (zA f)];change min x.1 (q2 D y w)=q2 D (g (x,y)) (g (x,w))
      rw[(qj D y w).2.2.2 hy hw,(qj D _ _).2.2.2 t u,(d x y).2 (zA f),(d x w).2 (zA f)]
      have Q : ∀a b c:qa,min a (min b c)=min (min a b) (min a c):=fun a b c=>by
       rcases qv b c with h|h
       · rw[qo h,qo (xQ a h)]
       · rw[qh h,qh (xQ a h)]
      rw[min_left_comm x.1 D.e.1,Q x.1 y.1 w.1]
 have S : ∀x y w:qI,g (j (x,y),w)=j (g (x,w),g (y,w)):=fun x y w=>by
  rw[p _ w,K,p w x,p w y]
 have B:qA j D.z:=fun x=>by
  have A:j (D.z,x)=D.z:=qb (by
   change q2 D D.z x=D.z.1;rcases qv x.1 D.z.1 with f|f
   · rw[(qj D D.z x).1 (qE _) f];exact qm f
   · rw[(qj D D.z x).2.2.2 (qE _) f,qo f,qh D.hze])
  exact⟨A,(n x D.z).trans A⟩
 have J:j (i1,i1)=D.e:=qb (by
  change q2 D i1 i1=D.e.1
  rw[(qj D i1 i1).2.2.2 D.z.2.2 D.z.2.2,jw];exact qo D.e.2.2)
 refine⟨⟨⟨⟨G,E⟩,n,⟨I,H⟩,K,S⟩,C⟩,p,B,J,fun x=> ?_,fun x y=> ?_⟩
 · change q2 D ⟨x.1,x.2.1,x.2.2.trans D.z.2.2⟩ i1=(D.theta x).1
   rw[(qj D _ i1).2.1 x.2.2 D.z.2.2,qC D.z (x:=⟨x.1,x.2.1,x.2.2.trans D.z.2.2⟩) x.2.2]
   exact qh (D.theta x).2.2
 · rw[(d _ _).1 x.2.2 y.2.2,qC D.z (x:=⟨x.1,x.2.1,x.2.2.trans D.z.2.2⟩) x.2.2,
    qC D.z (x:=⟨y.1,y.2.1,y.2.2.trans D.z.2.2⟩) y.2.2]
private theorem vm {d f : zY 0 1} (h : xd d f i0 i1) : ∃ D : jf, d = vn D ∧ f = vh D := by
 have a2:zD f:=(vp vt h).2;obtain⟨⟨ha,hac,hm,hld,_⟩,hmz⟩:=h;obtain⟨E,ad,_⟩:=zU hm hmz
 obtain⟨z,G,_⟩:=xJ vt ha hac;obtain⟨hz_pos,J,H⟩:=jC ha hac G;let e:qI:=d (i1,i1)
 have Z : ∀x:qI,d (x,x)=f (x,e):=fun x=>by
  change d (x,x)=f (x,d (i1,i1));rw[hld,(hm.2 x).2]
 have hze:z.1≤e.1:=by
  have:z.1=(f (z,e)).1:=qq qn ((G z).1.symm.trans (Z z))
  exact this.trans_le ((E z e).trans (qR _ _))
 have B : ∀x:qI,x.1≤z.1→d (x,x)=x:=fun x l=> qb (qZ
  ((qq qn (Z x)).trans_le ((E x e).trans (ql _ _)))
  ((qp x.1 x.1).trans (H x x l l)))
 have g : ∀x y:qI,x.1≤z.1→y.1≤z.1→(d (x,y)).1=max x.1 y.1:=by
  have A : ∀x y₁ y₂:qI,x.1≤z.1→y₁.1≤y₂.1→y₂.1≤z.1 →
   (d (x,y₁)).1≤(d (x,y₂)).1:=fun x y₁ y₂ l q a3=>by
   let I:zY 0 z.1:=
    { toFun := fun p =>
        ⟨(d (⟨p.1.1,p.1.2.1,p.1.2.2.trans z.2.2⟩,⟨p.2.1,p.2.2.1,p.2.2.2.trans z.2.2⟩)).1,
         (d _).2.1,J _ _ p.1.2.2 p.2.2.2⟩
      continuous_toFun:=qi (qc.comp
        (d.continuous.comp ((qi (qc.comp qD) _).prodMk (qi (qc.comp qz) _)))) _}
   let φ:=zg hz_pos;let lft (a:qd (0:qa) z.1):qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩
   have r : ∀a b:qd (0:qa) z.1,(I (a,b)).1=(d (lft a,lft b)).1:=fun _ _=>rfl
   have Q : ∀a b:qd (0:qa) z.1,lft (I (a,b))=d (lft a,lft b):=fun a b=>qb (r a b)
   have a8:qK (qk φ I) i0:=xg hz_pos▸qG φ ⟨fun a b c=>qb (by
    rw[r,r,Q,Q];exact qq qn (ha.1 _ _ _)),
    fun a=>⟨qb (by rw[r];exact qq qn (ha.2 (lft a)).1),
     qb (by rw[r];exact qq qn (ha.2 (lft a)).2)⟩⟩
   have ab:qA (qk φ I) i1:=z9 hz_pos▸zj φ
    fun a=>⟨qb (by rw[r];exact qq qn (G (lft a)).1),
     qb (by rw[r];exact qq qn (G (lft a)).2)⟩
   have h1:=(vg a8 ab).2.2.1 (φ ⟨x.1,x.2.1,l⟩) (φ ⟨y₁.1,y₁.2.1,q.trans a3⟩) (φ ⟨y₂.1,y₂.2.1,a3⟩)
    (by simp only[φ,zg,Homeomorph.homeomorph_mk_coe,sub_zero];exact zf q hz_pos.le)
   simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,φ,zg,I,sub_zero] at h1
   exact(x3 hz_pos).mp h1
  intro x y l q;apply qZ _ (H x y l q)
  rcases qv x.1 y.1 with N|a0
  · rw[qf N,hac x y];exact(A y x y q N q).trans (qq qn (B y q)).le
  · rw[qm a0];exact(A x y x l a0 l).trans (qq qn (B x l)).le
 have O:f (z,z)=z:=by
  calc f (z,z)=f (z,d (z,i1)):=by rw[(G i1).1]
    _=d (f (z,z),f (z,i1)):=hld z z i1
    _=d (f (z,z),z):=by rw[(hm.2 z).2]
    _=z:=(G _).2
 have s : ∀x:qI,x.1≤z.1→f (z,x)=x∧f (x,z)=x:=(xO hm hmz O).1
 have M : ∀x:qI,x.1≤z.1→z.1≤(d (x,i1)).1:=fun x l=>by
  have h1:f (z,d (x,i1))=z:=by
   rw[hld,(s x l).1,(hm.2 z).2,(G x).2]
  exact(qq qn h1.symm).trans_le ((E z _).trans (qR _ _))
 let theta:C(qd (0:qa) z.1,qd z.1 1):=
  { toFun := fun x =>
      let xI:qI:=⟨x.1,x.2.1,x.2.2.trans z.2.2⟩
      ⟨(d (xI,i1)).1,M xI x.2.2,(d (xI,i1)).2.2⟩
    continuous_toFun:=qi (qc.comp (d.continuous.comp
      ((qi qc _).prodMk qe))) _}
 have a1:(theta ⟨0,qE 0,hz_pos.le⟩).1=1:=qq qn (ha.2 i1).1
 have a4:(theta ⟨z.1,hz_pos.le,qE z.1⟩).1=z.1:=qq qn (G i1).1
 have m : ∀y:qI,z.1≤y.1 → ∃u:qI,u.1≤z.1∧d (u,i1)=y:=fun y q=>by
  have aa:zd (fun t:qa=>(d (qg t,i1)).1) (qd 0 z.1):=(qc.comp (d.continuous.comp
   (qU.prodMk qe))).continuousOn
  obtain⟨t,ht,a7⟩:=jL z.2.1 aa
   ⟨by change (d (qg z.1,i1)).1≤y.1;rw[zu z,(G i1).1];exact q,
       by change y.1≤(d (qg 0,i1)).1
          rw[qr ⟨qE 0,qx⟩];change y.1≤(d (i0,i1)).1
          rw[(ha.2 i1).1];exact y.2.2⟩
  exact⟨⟨t,ht.1,ht.2.trans z.2.2⟩,ht.2,
   qb (by dsimp only at a7;rwa[qr ⟨ht.1,ht.2.trans z.2.2⟩] at a7)⟩
 have o : ∀x y:qI,x.1≤z.1→z.1≤y.1→f (x,y)=x:=fun x y l q=>by
  obtain⟨u,hu,rfl⟩:=m y q;have S:(f (x,u)).1≤x.1:=(E x u).trans (ql _ _);rw[hld,(hm.2 x).2]
  exact qb ((g _ x (S.trans l) l).trans (qf S))
 have X : ∀x y:qI,x.1≤z.1→z.1≤y.1→f (y,d (x,i1))=d (x,y):=by
  intro x y l q;rw[hld,a2 y x,o x y l q,(hm.2 y).2]
 have n : ∀a b:qd (0:qa) z.1,a.1≤b.1→(theta b).1≤(theta a).1:=by
  intro a b a9;let aI:qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩;let bI:qI:=⟨b.1,b.2.1,b.2.2.trans z.2.2⟩
  have U:d (aI,bI)=bI:=qb ((g aI bI a.2.2 b.2.2).trans (qf a9))
  have h1:d (bI,i1)=f (d (aI,i1),d (bI,i1)):=by
   rw[X bI (d (aI,i1)) b.2.2 (M aI a.2.2),←ha.1,hac bI aI,U]
  change (d (bI,i1)).1≤(d (aI,i1)).1;exact(qq qn h1).trans_le ((E _ _).trans (ql _ _))
 have k : ∀x y:qI,x.1≤z.1→z.1≤y.1 →
  (d (x,y)).1=min y.1 (d (x,i1)).1:=fun x y l q=>by
  obtain⟨u,hu,rfl⟩:=m y q;have h1:d (x,d (u,i1))=d (d (x,u),i1):=(ha.1 x u i1).symm;rw[h1]
  rcases qv x.1 u.1 with S|a6
  · have K:d (x,u)=u:=qb ((g x u l hu).trans (qf S))
    rw[K];exact(qo (n ⟨x.1,x.2.1,l⟩ ⟨u.1,u.2.1,hu⟩ S)).symm
  · have K:d (x,u)=x:=qb ((g x u l hu).trans (qm a6))
    rw[K];exact(qh (n ⟨u.1,u.2.1,hu⟩ ⟨x.1,x.2.1,l⟩ a6)).symm
 have T : ∀y₁ y₂:qI,z.1≤y₁.1→z.1≤y₂.1→(f (y₁,y₂)).1=min y₁.1 y₂.1:=by
  intro y₁ y₂ F L;obtain⟨x,l,rfl⟩:=m y₂ L;rw[X x y₁ l F,k x y₁ l F]
 have R : ∀y₁ y₂:qI,z.1≤y₁.1→z.1≤y₂.1 →
  (d (y₁,y₂)).1=min e.1 (min y₁.1 y₂.1):=fun y₁ y₂ F L=>by
  obtain⟨j,v,rfl⟩:=m y₁ F;obtain⟨i,w,rfl⟩:=m y₂ L;have V:d (d (j,i1),d (i,i1))=d (d (j,i),e):=by
   dsimp[e];rw[ha.1 j i1,←ha.1 i1 i,hac i1 i,ha.1 i i1,←ha.1]
  have ac:(d (j,i)).1≤z.1:=J j i v w;rw[V,k _ e ac hze];congr 1
  rcases qv j.1 i.1 with Y|W
  · have K:d (j,i)=i:=qb ((g j i v w).trans (qf Y))
    rw[K];exact(qh (n ⟨j.1,j.2.1,v⟩ ⟨i.1,i.2.1,w⟩ Y)).symm
  · have K:d (j,i)=j:=qb ((g j i v w).trans (qm W))
    rw[K];exact(qo (n ⟨i.1,i.2.1,w⟩ ⟨j.1,j.2.1,v⟩ W)).symm
 let tSub:zY 0 z.1:=
  { toFun := fun p =>
      let xI:qI:=⟨p.1.1,p.1.2.1,p.1.2.2.trans z.2.2⟩;let yI:qI:=⟨p.2.1,p.2.2.1,p.2.2.2.trans z.2.2⟩
      ⟨(f (xI,yI)).1,(f _).2.1,(E xI yI).trans ((ql _ _).trans p.1.2.2)⟩
    continuous_toFun:=qi (qc.comp (f.continuous.comp
      ((qi (qc.comp qD) _).prodMk (qi (qc.comp qz) _)))) _}
 let D:jf:=
  { z:=z,e:=e,hz_pos:=hz_pos,hze:=hze,theta:=theta
    htheta_anti:=n,htheta_zero:=a1,htheta_z:=a4,tSub:=tSub
    htSub_mon:=
      let lft (a:qd (0:qa) z.1):qI:=⟨a.1,a.2.1,a.2.2.trans z.2.2⟩
      have P : ∀a b,(tSub (a,b)).1=(f (lft a,lft b)).1:=fun _ _=>rfl
      have a5 : ∀a b,lft (tSub (a,b))=f (lft a,lft b):=fun a b=>qb (P a b)
      ⟨fun a b c=>qb (by
         rw[P,P,a5,a5];exact qq qn (hm.1 _ _ _)),
       fun a=>⟨qb (by rw[P];exact qq qn (s (lft a) a.2.2).1),
                 qb (by rw[P];exact qq qn (s (lft a) a.2.2).2)⟩⟩
    htSub_abs:=fun a=>
      let lft (b:qd (0:qa) z.1):qI:=⟨b.1,b.2.1,b.2.2.trans z.2.2⟩
      ⟨qb (by
         change (f (i0,lft a)).1=0;exact qq qn (hmz (lft a)).1),
       qb (by
         change (f (lft a,i0)).1=0;exact qq qn (hmz (lft a)).2)⟩}
 refine⟨D,?_,?_⟩
 · ext⟨x,y⟩;change (d (x,y)).1=q2 D x y
   rcases qv x.1 z.1 with l|l<;>rcases qv y.1 z.1 with q|q
   · rw[(qj D x y).1 l q,g x y l q]
   · rw[(qj D x y).2.1 l q,k x y l q,qC z l];rfl
   · rw[(qj D x y).2.2.1 l q,hac x y,k y x q l,qC z q];rfl
   · rw[(qj D x y).2.2.2 l q,R x y l q]
 · ext⟨x,y⟩
   change (f (x,y)).1=if x.1≤z.1∧y.1≤z.1 then _ else _;split_ifs with N
   · rw[qC z N.1,qC z N.2];rfl
   · rcases qv x.1 z.1 with l|l
     · have q:z.1≤y.1:=q9 fun h'=>N ⟨l,h'.le⟩;rw[o x y l q,qo (l.trans q)]
     · rcases qv y.1 z.1 with q|q
       · rw[a2 x y,o y x q l,qh (q.trans l)]
       · exact T x y l q
private theorem Qk (a b : jf) (i : vn a = vn b) (p : vh a = vh b) : a.z = b.z ∧ a.e = b.e ∧
 (∀ x : qI, x.1 ≤ a.z.1 → (a.theta (xc a.z x.1)).1 = (b.theta (xc b.z x.1)).1) ∧
 (∀ x y : qI, x.1 ≤ a.z.1 → y.1 ≤ a.z.1 → (a.tSub (xc a.z x.1, xc a.z y.1)).1 =
 (b.tSub (xc b.z x.1, xc b.z y.1)).1) := by
 obtain⟨_,_,l,o,d,j⟩:=zO a;obtain⟨_,_,m,n,f,k⟩:=zO b;have h:a.z=b.z:=vx (i▸l) m
 have he:a.e=b.e:=o.symm.trans (by rw[i,n]);refine⟨h,he,fun x hx=> ?_,fun x y hx hy=> ?_⟩
 · have c:x.1≤b.z.1:=h▸hx;rw[qC a.z hx,qC b.z c,←d ⟨x.1,x.2.1,hx⟩,←f ⟨x.1,x.2.1,c⟩,i]
 · have c:x.1≤b.z.1:=h▸hx;have g:y.1≤b.z.1:=h▸hy
   rw[qC a.z hx,qC a.z hy,qC b.z c,qC b.z g,←j ⟨x.1,x.2.1,hx⟩ ⟨y.1,y.2.1,hy⟩,
    ←k ⟨x.1,x.2.1,c⟩ ⟨y.1,y.2.1,g⟩,p]
private theorem jz (D : jf) (x : qI) : (vn D (x, x)).1 = min D.e.1 x.1 ∧
 vn D (vn D (x, x), vn D (x, x)) = vn D (x, x) ∧ ((∀ y : qI, vn D (y, y) = y) ↔ D.e = i1) := by
 have b : ∀y:qI,(vn D (y,y)).1=min D.e.1 y.1:=fun y=>by
  change q2 D y y=min D.e.1 y.1;rcases qv y.1 D.z.1 with hy|hy
  · rw[(qj D y y).1 hy hy,vQ,qh (hy.trans D.hze)]
  · rw[(qj D y y).2.2.2 hy hy,jw]
 refine⟨b x,qb (by rw[b (vn D (x,x)),b x,←xq,jw]),
  ⟨fun a=>(zO D).2.2.2.1.symm.trans (a i1),fun c y=>qb (by rw[b y,c];exact qh y.2.2)⟩⟩
private theorem Qj (d c : jf) : (∃ φ : qI ≃ₜ qI, qk φ (vn d) = vn c ∧ qk φ (vh d) = vh c) ↔
 ∃ φ : qI ≃ₜ qI, zV (fun x : qI => (φ x : qa)) ∧ φ i0 = i0 ∧ φ i1 = i1 ∧ φ d.z = c.z ∧ φ d.e = c.e ∧
 (∀ x : qI, x.1 ≤ d.z.1 → (φ ⟨(d.theta (xc d.z x.1)).1,
 d.z.2.1.trans (d.theta _).2.1, (d.theta _).2.2⟩).1 = (c.theta (xc c.z (φ x).1)).1) ∧
 (∀ x y : qI, x.1 ≤ d.z.1 → y.1 ≤ d.z.1 → (φ ⟨(d.tSub (xc d.z x.1, xc d.z y.1)).1,
 (d.tSub _).2.1, (d.tSub _).2.2.trans d.z.2.2⟩).1 =
 (c.tSub (xc c.z (φ x).1, xc c.z (φ y).1)).1) := by
 obtain⟨C,_,I,L,s,F⟩:=zO d;obtain⟨B,_,G,J,t,H⟩:=zO c;constructor
 · rintro⟨φ,ha,hm⟩
   have K:φ i0=i0:=zQ (ha▸qG φ C.1.1) B.1.1;have D:φ i1=i1:=zQ (hm▸qG φ C.1.2.2.1) B.1.2.2.1
   have f:=zR K D;have p:φ d.z=c.z:=vx (ha▸zj φ I) G;have he:φ d.e=c.e:=by
    rw[←J,←ha,←D];simp[qk,L]
   refine⟨φ,f,K,D,p,he,fun x hx=> ?_,fun x y hx hy=> ?_⟩
   · have j:(φ x).1≤c.z.1:=p▸f.monotone (qP.mp hx)
     rw[qC c.z j,←t ⟨(φ x).1,(φ x).2.1,j⟩];have A:(⟨(φ x).1,(φ x).2.1,j.trans c.z.2.2⟩:qI)=φ x:=rfl
     rw[A,←ha,←D];simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];congr 2;apply qb
     rw[qC d.z hx,←s ⟨x.1,x.2.1,hx⟩]
   · have j:(φ x).1≤c.z.1:=p▸f.monotone (qP.mp hx)
     have r:(φ y).1≤c.z.1:=p▸f.monotone (qP.mp hy)
     have N:(c.tSub (xc c.z (φ x).1,xc c.z (φ y).1)).1 =
      (vh c (φ x,φ y)).1:=by
      rw[qC c.z j,qC c.z r];exact(H ⟨(φ x).1,(φ x).2.1,j⟩ ⟨(φ y).1,(φ y).2.1,r⟩).symm
     have M:(φ (vh d (x,y))).1=(qk φ (vh d) (φ x,φ y)).1:=by
      simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
     rw[N,←hm,←M];congr 2;apply qb
     rw[qC d.z hx,qC d.z hy];exact(F ⟨x.1,x.2.1,hx⟩ ⟨y.1,y.2.1,hy⟩).symm
 · rintro⟨φ,f,K,D,p,he,w,ht⟩
   have g : ∀x:qI,x.1≤d.z.1↔(φ x).1≤c.z.1:=fun x=> ⟨fun h=>p▸f.monotone (qP.mp h),
    fun h=>by
     by_contra E
     exact h.not_gt (p▸f (qF.mp (qH E)))⟩
   have i : ∀a b:qI,(φ ⟨min a.1 b.1,ze a.2.1 b.2.1,qu a.2.2⟩).1=min (φ a).1 (φ b).1:=fun a b=>by
    rcases qv a.1 b.1 with h|h
    · have m:(⟨min a.1 b.1,ze a.2.1 b.2.1,qu a.2.2⟩:qI)=a:=qb (qo h);rw[m,qo (f.monotone (qP.mp h))]
    · have m:(⟨min a.1 b.1,ze a.2.1 b.2.1,qu a.2.2⟩:qI)=b:=qb (qh h);rw[m,qh (f.monotone (qP.mp h))]
   have o : ∀a b:qI,(φ ⟨max a.1 b.1,z4 a.2.1,q4 a.2.2 b.2.2⟩).1=max (φ a).1 (φ b).1:=fun a b=>by
    rcases qv a.1 b.1 with h|h
    · have m:(⟨max a.1 b.1,z4 a.2.1,q4 a.2.2 b.2.2⟩:qI)=b:=qb (qf h);rw[m,qf (f.monotone (qP.mp h))]
    · have m:(⟨max a.1 b.1,z4 a.2.1,q4 a.2.2 b.2.2⟩:qI)=a:=qb (qm h);rw[m,qm (f.monotone (qP.mp h))]
   refine⟨φ,?_,?_⟩
   · ext⟨u,v⟩
     obtain⟨x,rfl⟩ : ∃x,φ x=u:=⟨φ.symm u,φ.apply_symm_apply u⟩
     obtain⟨y,rfl⟩ : ∃y,φ y=v:=⟨φ.symm v,φ.apply_symm_apply v⟩
     simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
     change (φ (vn d (x,y))).1=q2 c (φ x) (φ y)
     rcases qv x.1 d.z.1 with hx|hx<;>rcases qv y.1 d.z.1 with hy|hy
     · have l:=(g x).mp hx;have n:=(g y).mp hy
       rw[(qj c _ _).1 l n,←o x y];congr 2;exact qb ((qj d x y).1 hx hy)
     · have l:=(g x).mp hx
       have n:c.z.1≤(φ y).1:=p▸f.monotone (qP.mp hy);rw[(qj c _ _).2.1 l n,←w x hx,←i]
       congr 2;exact qb ((qj d x y).2.1 hx hy)
     · have l:c.z.1≤(φ x).1:=p▸f.monotone (qP.mp hx)
       have n:=(g y).mp hy;rw[(qj c _ _).2.2.1 l n,←w y hy,←i]
       congr 2;exact qb ((qj d x y).2.2.1 hx hy)
     · have l:c.z.1≤(φ x).1:=p▸f.monotone (qP.mp hx)
       have n:c.z.1≤(φ y).1:=p▸f.monotone (qP.mp hy);rw[(qj c _ _).2.2.2 l n,←he,←i x y,←i]
       congr 2;exact qb ((qj d x y).2.2.2 hx hy)
   · ext⟨u,v⟩
     obtain⟨x,rfl⟩ : ∃x,φ x=u:=⟨φ.symm u,φ.apply_symm_apply u⟩
     obtain⟨y,rfl⟩ : ∃y,φ y=v:=⟨φ.symm v,φ.apply_symm_apply v⟩
     simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];by_cases k:x.1≤d.z.1∧y.1≤d.z.1
     · have q:(φ x).1≤c.z.1∧(φ y).1≤c.z.1:=⟨(g x).mp k.1,(g y).mp k.2⟩
       change (φ (vh d (x,y))).1=if (φ x).1≤c.z.1∧(φ y).1≤c.z.1 then _ else _
       rw[qO q,←ht x y k.1 k.2];congr 2;apply qb;dsimp[vh];rw[qO k]
     · have q : ¬((φ x).1≤c.z.1∧(φ y).1≤c.z.1):=fun h=>k ⟨(g x).mpr h.1,(g y).mpr h.2⟩
       change (φ (vh d (x,y))).1=if (φ x).1≤c.z.1∧(φ y).1≤c.z.1 then _ else _;rw[zL q,←i x y]
       congr 2;apply qb;dsimp[vh];rw[zL k]
private theorem v2 {b a : zY 0 1} (h : xd b a i0 i1)
 (f : ∀ x : qI, 0 < x.1 → x.1 < 1 → a (x, x) ≠ x) : b = qW := by
 obtain⟨D,rfl,d⟩:=vm h;have c:D.z=i1:=by
  by_contra g
  have i:D.z.1<1:=qy D.z.2.2 fun he=>g (qb he);refine f D.z D.hz_pos i ?_
  rw[d];apply qb;dsimp[vh];rw[qO ⟨qE _,qE _⟩,qC D.z (qE _),(D.htSub_mon.2 _).1]
 ext⟨x,y⟩;change q2 D x y=max x.1 y.1;exact(qj D x y).1 (c.symm▸x.2.2) (c.symm▸y.2.2)
private noncomputable def vS (z e : qa) (d : 0 < z) (hze : z ≤ e) (f : e ≤ 1) : jf where
  z := ⟨z, d.le, hze.trans f⟩
  e := ⟨e, (d.trans_le hze).le, f⟩
  hz_pos := d
  hze := hze
  theta :=
    { toFun := fun x => ⟨1 - (1 - z) / z * x.1,
        by
          have h : (1 - z) / z * x.1 ≤ 1 - z := by
            have : (1 - z) / z * x.1 ≤ (1 - z) / z * z :=
              zZ x.2.2 (qV (by linarith) d.le)
            rwa [div_mul_cancel₀ _ d.ne'] at this
          linarith,
        by
          have : 0 ≤ (1 - z) / z * x.1 := zk (qV (by linarith) d.le) x.2.1
          linarith⟩
      continuous_toFun := qi
        (qe.sub (qe.mul qc)) _ }
  htheta_anti := fun x y g => sub_le_sub_left
    (zZ g (qV (by linarith) d.le)) 1
  htheta_zero := by simp
  htheta_z := by dsimp; rw [div_mul_cancel₀ _ d.ne']; ring
  tSub :=
    { toFun := fun p => ⟨min p.1.1 p.2.1, ze p.1.2.1 p.2.2.1, qu p.1.2.2⟩
      continuous_toFun := qi
        ((qc.comp qD).min
         (qc.comp qz)) _ }
  htSub_mon := ⟨fun a b c => qb (xq a.1 b.1 c.1),
    fun a => ⟨qb (qh a.2.2), qb (qo a.2.2)⟩⟩
  htSub_abs := fun a => ⟨qb (qo a.2.1), qb (qh a.2.1)⟩
private theorem jx {a b : zY 0 1} (h : x7 a b i0 i0) : ∀ x : qI, a (x, x) = x := by
 have he:a (i0,i0)=i0:=(h.1.2 i0).1;intro x
 calc a (x,x)=a (b (x,i0),b (x,i0)):=by rw[(h.2.2.1.2 x).2]
   _=b (x,a (i0,i0)):=(h.2.2.2.1 x i0 i0).symm
   _=x:=by rw[he,(h.2.2.1.2 x).2]
private theorem kR : x7 qW za i0 i0 := by
 refine⟨xx,vJ,xn,fun x y w=> ?_,fun x y w=> ?_⟩
 · apply qb
   change x.1+max y.1 w.1-x.1*max y.1 w.1 =max (x.1+y.1-x.1*y.1) (x.1+w.1-x.1*w.1)
   rcases qv y.1 w.1 with h|h
   · rw[qf h,qf (by nlinarith [x.2.2])]
   · rw[qm h,qm (by nlinarith [x.2.2])]
 · rw[j3 _ w,j3 x w,j3 y w]
   apply qb
   change w.1+max x.1 y.1-w.1*max x.1 y.1 =max (w.1+x.1-w.1*x.1) (w.1+y.1-w.1*y.1)
   rcases qv x.1 y.1 with h|h
   · rw[qf h,qf (by nlinarith [w.2.2])]
   · rw[qm h,qm (by nlinarith [w.2.2])]
private noncomputable def jO : zY 0 1 where
  toFun p :=
    let v := if p.1.1 ≤ 2 / 3 then
        if p.2.1 ≤ 2 / 3 then max p.1.1 p.2.1 else min p.2.1 (max (2 / 3) (1 - p.1.1))
      else
        if p.2.1 ≤ 2 / 3 then min p.1.1 (max (2 / 3) (1 - p.2.1)) else min p.1.1 p.2.1
    ⟨v, by
      dsimp [v]; split_ifs
      · exact z4 p.1.2.1
      · exact ze p.2.2.1 (by linarith [qp (2 / 3 : qa) (1 - p.1.1)])
      · exact ze p.1.2.1 (by linarith [qp (2 / 3 : qa) (1 - p.2.1)])
      · exact ze p.1.2.1 p.2.2.1,
     by
      dsimp [v]; split_ifs
      · exact q4 p.1.2.2 p.2.2.2
      · exact qu p.2.2.2
      · exact qu p.1.2.2
      · exact qu p.1.2.2⟩
  continuous_toFun := by
    let D : jf :=
      { z := ⟨2 / 3, by norm_num, by norm_num⟩
        e := i1
        hz_pos := by norm_num
        hze := by dsimp [i1]; norm_num
        theta :=
          { toFun := fun x => ⟨max (2 / 3) (1 - x.1), qp _ _,
              q4 (by norm_num) (by linarith [x.2.1])⟩
            continuous_toFun := qi
              (qe.max (qe.sub qc)) _ }
        htheta_anti := fun a b h => jp _ (by linarith)
        htheta_zero := by dsimp; norm_num
        htheta_z := by dsimp; norm_num
        tSub :=
          { toFun := fun q => ⟨min q.1.1 q.2.1, ze q.1.2.1 q.2.2.1, qu q.1.2.2⟩
            continuous_toFun := qi
              ((qc.comp qD).min
               (qc.comp qz)) _ }
        htSub_mon := ⟨fun a b c => qb (xq a.1 b.1 c.1),
          fun a => ⟨qb (qh a.2.2), qb (qo a.2.2)⟩⟩
        htSub_abs := fun a => ⟨qb (qo a.2.1), qb (qh a.2.1)⟩ }
    refine (vn D).continuous.congr fun p => qb ?_
    change q2 D p.1 p.2 = _
    dsimp [q2, D, i1]; split_ifs with f d d
    · rfl
    · rw [qC ⟨2 / 3, by norm_num, by norm_num⟩ f]
    · rw [qC ⟨2 / 3, by norm_num, by norm_num⟩ d]
    · exact qh (qu p.1.2.2)
private noncomputable def vV : zY 0 1 where
  toFun p :=
    let c := min p.1.1 (min (1 / 3) (1 - p.1.1))
    ⟨max c (min p.1.1 p.2.1),
      k3 (ze p.1.2.1 p.2.2.1),
      q4 ((ql _ _).trans p.1.2.2) (qu p.1.2.2)⟩
  continuous_toFun := by
    have a : Continuous (fun p : qI × qI => p.1.1) :=
      qc.comp qD
    have b : Continuous (fun p : qI × qI => p.2.1) :=
      qc.comp qz
    exact qi
      ((a.min (qe.min (qe.sub a))).max (a.min b)) _
private theorem kL : x7 jO vV i0 i1 ∧ ¬ zD vV := by
 let a (x y:qa):qa:=if x≤2/3 then if y≤2/3 then max x y else min y (max (2/3) (1-x))
  else if y≤2/3 then min x (max (2/3) (1-y)) else min x y
 let c (x:qa):qa:=min x (min (1/3) (1-x));let m (x y:qa):qa:=max (c x) (min x y)
 have hD : ∃D:jf,jO=vn D:=by
  refine⟨{
   z:=⟨2/3,by norm_num,by norm_num⟩,e:=i1,hz_pos:=by norm_num,
   hze:=by dsimp[i1];norm_num,
   theta := { toFun := fun x => ⟨max (2 / 3) (1 - x.1), qp _ _,
                q4 (by norm_num) (by linarith [x.2.1])⟩
              continuous_toFun:=qi
                (qe.max (qe.sub qc)) _},
   htheta_anti:=fun u v h=>jp _ (by linarith),
   htheta_zero:=by dsimp;norm_num,htheta_z:=by dsimp;norm_num,
   tSub := { toFun := fun q => ⟨min q.1.1 q.2.1, ze q.1.2.1 q.2.2.1,
               qu q.1.2.2⟩
             continuous_toFun:=qi
               ((qc.comp qD).min (qc.comp qz)) _},
   htSub_mon:=⟨fun u v w=>qb (xq u.1 v.1 w.1),fun u=>⟨qb (qh u.2.2),qb (qo u.2.2)⟩⟩,
   htSub_abs:=fun u=>⟨qb (qo u.2.1),qb (qh u.2.1)⟩},?_⟩
  ext p;change _=q2 _ p.1 p.2;dsimp[jO,q2,i1];split_ifs with n J J
  · rfl
  · rw[qC ⟨2/3,by norm_num,by norm_num⟩ n]
  · rw[qC ⟨2/3,by norm_num,by norm_num⟩ J]
  · exact(qh (qu p.1.2.2)).symm
 obtain⟨D,a0⟩:=hD;obtain⟨ad,_,_,_,_,_⟩:=zO D
 have ax : ∀x y:qa,m x y=max (c x) (min x y):=fun _ _=>rfl
 have b : ∀x:qa,0≤x→x≤1 →(x≤1/3 → c x=x) ∧(1/3≤x→x≤2/3 → c x=1/3) ∧(2/3≤x → c x=1-x):=fun x _ _=>
  ⟨fun h=>by
   dsimp[c];rw[qo (by linarith:(1/3:qa)≤1-x),qo h],
   fun n J=>by
    dsimp[c];rw[qo (by linarith:(1/3:qa)≤1-x),qh n],
   fun h=>by
    dsimp[c]
    rw[qh (by linarith:1-x≤1/3),qh (by linarith:1-x≤x)]⟩
 have L : ∀x y z:qI,vV (vV (x,y),z) =vV (x,vV (y,z)):=fun x y z=>qb (by
  change m (m x.1 y.1) z.1=m x.1 (m y.1 z.1);rcases qv x.1 (1/3) with aa|aa
  · have n:=(b x.1 x.2.1 x.2.2).1 aa
    have i : ∀t:qa,m x.1 t=x.1:=fun t=>by
     dsimp[m];rw[n];exact qm (ql _ _)
    rw[i,i,i]
  · have a9 : ∀u v w:qa,1/3≤u→u≤1→0≤v→v≤1→0≤w→w≤1 →
     m (m u v) w=m u (m v w):=fun u v w Q aA H M aH aI=>by
     have N:c u=min (1/3) (1-u):=qh ((ql _ _).trans Q);have a4:c v=min v (min (1/3) (1-v)):=rfl
     have j:0≤min u v∧min u v≤1:=⟨ze (by linarith) H,(ql _ _).trans aA⟩;dsimp only[m]
     have P:c (max (c u) (min u v))=max (c u) (c (min u v)):=by
      rcases qv (min u v) (c u) with h|h
      · have U:c u≤1/3:=by rw[N];exact ql _ _
        have af:0≤c u:=by rw[N];exact ze (by norm_num) (by linarith)
        have ai:c u≤1:=U.trans (by norm_num);have ao:=(b (c u) af ai).1 U
        have ar:=(b _ j.1 j.2).1 (h.trans U);rw[qm h,ao,ar,qm h]
      · rw[qf h]
        rcases qv (min u v) (1/3) with n|n
        · rw[(b _ j.1 j.2).1 n,qf h]
        · rcases qv (min u v) (2/3) with J|J
          · rw[(b _ j.1 j.2).2.1 n J,qf (by rw[N];exact ql _ _)]
          · have aF:2/3≤u:=J.trans (ql u v)
            have a5:min (1/3:qa) (1-u)=1-u:=qh (by linarith)
            have a7:max (1-u) (1-min u v)=1-min u v:=qf (sub_le_sub_left (ql u v) 1)
            rw[(b _ j.1 j.2).2.2 J,N,a5,a7]
     have a2 : ∀p q r:qa,min (max p q) r=max (min p r) (min q r):=fun p q r=>by
      rcases qv p q with ah|ac
      · rw[qf ah,qf (min_le_min_right r ah)]
      · rw[qm ac,qm (min_le_min_right r ac)]
     have ak : ∀p q r:qa,min p (max q r)=max (min p q) (min p r):=fun p q r=>by
      rw[jv,a2,jv q,jv r]
     rw[P,a2,ak,←xq u v w,xs (c u) (c (min u v)) (max (min (c u) w) (min (min u v) w)),
      ←xs (c (min u v)) (min (c u) w) (min (min u v) w),
      kc (c (min u v)) (min (c u) w),
      xs (min (c u) w) (c (min u v)) (min (min u v) w),
      ←xs (c u) (min (c u) w),qm (ql (c u) w),
      ←xs (c u) (c (min u v)),←xs (c u) (min u (c v))]
     congr 1
     have a8:min u (c v)=c v:=qh (((qR _ _).trans (ql _ _)).trans Q);rw[a8];rcases qv u v with E|aE
     · rw[qo E,vQ];symm;apply qm
       rw[N,a4];exact(qR _ _).trans (xQ _ (by linarith))
     · rw[qh aE]
    exact a9 x.1 y.1 z.1 aa x.2.2 y.2.1 y.2.2 z.2.1 z.2.2)
 have aj : ∀x:qI,vV (i1,x)=x∧vV (x,i1)=x:=fun x=> ⟨qb (by
  change max (min (1:qa) (min (1/3) (1-1))) (min 1 x.1)=x.1
  have h0:min (1:qa) (min (1/3) (1-1))=0:=by norm_num
  rw[h0,qh x.2.2,qf x.2.1]),
  qb (by
   change max (c x.1) (min x.1 1)=x.1
   rw[qo x.2.2,qf (ql _ _)])⟩
 have am : ∀x y w:qI,vV (x,jO (y,w)) =jO (vV (x,y),vV (x,w)):=fun x y w=>qb (by
  have O : ∀u S T:qa,S≤T→m u S≤m u T:=fun u S T h=> jp _ (xQ _ h)
  have I : ∀u v:qa,u≤2/3→m u v≤2/3:=fun u v F=> q4 ((ql _ _).trans F) ((ql _ _).trans F)
  change m x.1 (a y.1 w.1)=a (m x.1 y.1) (m x.1 w.1);by_cases hx:x.1≤2/3
  · have n:=I x.1 y.1 hx;have J:=I x.1 w.1 hx
    have hR:a (m x.1 y.1) (m x.1 w.1)=max (m x.1 y.1) (m x.1 w.1):=by simp[a,n,J]
    rw[hR];by_cases s:y.1≤2/3<;>by_cases k:w.1≤2/3
    · have P:a y.1 w.1=max y.1 w.1:=by simp[a,s,k]
      rw[P];rcases qv y.1 w.1 with h|h
      · rw[qf h,qf (O x.1 y.1 w.1 h)]
      · rw[qm h,qm (O x.1 w.1 y.1 h)]
    · have P:a y.1 w.1=min w.1 (max (2/3) (1-y.1)):=by simp[a,s,k]
      have a6:2/3≤a y.1 w.1:=by rw[P];exact ze (by linarith) (qp _ _)
      have i : ∀t,2/3≤t→m x.1 t=x.1:=fun t ht=>by
       dsimp[m];rw[qo (hx.trans ht),qf (ql _ _)]
      rw[i _ a6,i w.1 (by linarith),qf (q4 (ql _ _) (ql _ _))]
    · have P:a y.1 w.1=min y.1 (max (2/3) (1-w.1)):=by simp[a,s,k]
      have a6:2/3≤a y.1 w.1:=by rw[P];exact ze (by linarith) (qp _ _)
      have i : ∀t,2/3≤t→m x.1 t=x.1:=fun t ht=>by
       dsimp[m];rw[qo (hx.trans ht),qf (ql _ _)]
      rw[i _ a6,i y.1 (by linarith),qm (q4 (ql _ _) (ql _ _))]
    · have P:a y.1 w.1=min y.1 w.1:=by simp[a,s,k]
      have i : ∀t,2/3≤t→m x.1 t=x.1:=fun t ht=>by
       dsimp[m];rw[qo (hx.trans ht),qf (ql _ _)]
      rw[i _ (by rw[P];exact ze (by linarith) (by linarith)),
       i y.1 (by linarith),i w.1 (by linarith),vQ]
  · have ay:c x.1=1-x.1:=(b x.1 x.2.1 x.2.2).2.2 (by linarith)
    have B : ∀t:qa,m x.1 t=max (1-x.1) (min x.1 t):=fun t=>by dsimp[m];rw[ay]
    have C : ∀t:qa,¬t≤2/3→m x.1 t=min x.1 t ∧ ¬m x.1 t≤2/3:=fun t ht=>by
     have aG:min x.1 t>2/3:=vA (by linarith) (by linarith)
     rw[B,qf (by linarith)];exact⟨rfl,by linarith⟩
    have o : ∀t:qa,t≤2/3→m x.1 t=max (1-x.1) t∧m x.1 t≤2/3:=fun t ht=>by
     rw[B,qh (by linarith)];exact⟨rfl,q4 (by linarith) ht⟩
    by_cases s:y.1≤2/3<;>by_cases k:w.1≤2/3
    · simp only[a,s,k,(o y.1 s).2,(o w.1 k).2,↓reduceIte]
      rw[(o _ (q4 s k)).1,(o y.1 s).1,(o w.1 k).1];rcases qv y.1 w.1 with h|h
      · rw[qf h,qf (jp _ h)]
      · rw[qm h,qm (jp _ h)]
    · have g:max (2/3:qa) (1-max (1-x.1) y.1) =
       min x.1 (max (2/3) (1-y.1)):=by
       rcases qv (1-x.1) y.1 with h|h
       · rw[qf h,qh (q4 (by linarith) (by linarith))]
       · rw[qm h,ke,qf (by linarith:(2/3:qa)≤x.1),
          qo (k3 (by linarith))]
      have R : ∀p q r:qa,min p (min q r)=min (min p q) (min p r):=fun p q r=>by
       rcases qv q r with h|h
       · rw[qo h,qo (xQ p h)]
       · rw[qh h,qh (xQ p h)]
      simp only[a,s,k,(o y.1 s).2,(C w.1 k).2,↓reduceIte]
      rw[(o y.1 s).1,(C w.1 k).1,g,B,qf (ze (by linarith) (ze (by linarith)
       (by linarith [qp (2/3:qa) (1-y.1)]))),R]
    · have g:max (2/3:qa) (1-max (1-x.1) w.1) =
       min x.1 (max (2/3) (1-w.1)):=by
       rcases qv (1-x.1) w.1 with h|h
       · rw[qf h,qh (q4 (by linarith) (by linarith))]
       · rw[qm h,ke,qf (by linarith:(2/3:qa)≤x.1),
          qo (k3 (by linarith))]
      have R : ∀p q r:qa,min p (min q r)=min (min p q) (min p r):=fun p q r=>by
       rcases qv q r with h|h
       · rw[qo h,qo (xQ p h)]
       · rw[qh h,qh (xQ p h)]
      simp only[a,s,k,(C y.1 s).2,(o w.1 k).2,↓reduceIte]
      rw[(C y.1 s).1,(o w.1 k).1,g,B,qf (ze (by linarith) (ze (by linarith)
       (by linarith [qp (2/3:qa) (1-w.1)]))),R]
    · have R : ∀p q r:qa,min p (min q r)=min (min p q) (min p r):=fun p q r=>by
       rcases qv q r with h|h
       · rw[qo h,qo (xQ p h)]
       · rw[qh h,qh (xQ p h)]
      simp only[a,s,k,(C y.1 s).2,(C w.1 k).2,↓reduceIte]
      rw[(C y.1 s).1,(C w.1 k).1,B,qf (ze (by linarith) (ze (by linarith) (by linarith))),R])
 have az : ∀x y w:qI,vV (jO (x,y),w) =jO (vV (x,w),vV (y,w)):=fun x y w=>qb (by
  change m (a x.1 y.1) w.1=a (m x.1 w.1) (m y.1 w.1);have A : ∀u v:qa,a u v=a v u:=fun u v=>by
   dsimp[a];split_ifs<;>first|rfl|exact kc u v|exact jv u v
  have f : ∀u:qa,0≤u→u≤2/3→m u w.1≤2/3 ∧(u≤1/3→m u w.1=u)∧(1/3≤u→m u w.1=max (1/3) (min u w.1)):=
   fun u l F=>⟨q4 ((ql _ _).trans F) ((ql _ _).trans F),
    fun h=>by dsimp[m];rw[(b u l (by linarith)).1 h];exact qm (ql _ _),
    fun h=>by dsimp[m];rw[(b u l (by linarith)).2.1 h F]⟩
  have a1 : ∀u v:qa,0≤u→u≤1→0≤v→v≤1→u≤v →
   m (a u v) w.1=a (m u w.1) (m v w.1):=fun u v l Q H M E=>by
   by_cases F:u≤2/3<;>by_cases hv:v≤2/3
   · have d:a u v=v:=by simp[a,F,hv,max_eq_right E]
     have ag:a (m u w.1) (m v w.1)=max (m u w.1) (m v w.1):=by
      simp[a,(f u l F).1,(f v H hv).1]
     have Y:m u w.1≤m v w.1:=q4 (by
      change c u≤max (c v) (min v w.1);rcases qv v (1/3) with Z|Z
      · rw[(b u l Q).1 (E.trans Z),(b v H M).1 Z];exact E.trans (qp _ _)
      · rw[(b v H M).2.1 Z hv]
        exact((qR _ _).trans (ql _ _)).trans (qp _ _))
      ((min_le_min_right w.1 E).trans (zT _ _))
     rw[d,ag,qf Y]
   · have d:a u v=min v (max (2/3) (1-u)):=by simp[a,F,hv]
     have K:=(f u l F).1;have a4:c v=1-v:=(b v H M).2.2 (by linarith)
     have j:m v w.1=max (1-v) (min v w.1):=by dsimp[m];rw[a4]
     have a3:2/3≤a u v:=by rw[d];exact ze (by linarith) (qp _ _)
     have aB:c (a u v)=1-a u v:=(b _ (by linarith) (by rw[d];exact(ql _ _).trans M)).2.2 a3
     have P:m (a u v) w.1=max (1-a u v) (min (a u v) w.1):=by dsimp[m];rw[aB]
     rw[P,j];by_cases k:w.1≤2/3
     · have V:max (1-v) (min v w.1)≤2/3:=q4 (by linarith) ((qR _ _).trans k)
       have hR:a (m u w.1) (max (1-v) (min v w.1)) =
        max (m u w.1) (max (1-v) (min v w.1)):=by simp[a,K,V]
       rw[hR,qh (k.trans a3),qh (by linarith:w.1≤v)];rcases qv u (1/3) with G|G
       · rw[(f u l F).2.1 G,d,qf (by linarith:(2/3:qa)≤1-u)]
         rcases qv v (1-u) with n|n
         · rw[qo n,←xs u (1-v) w.1,qf (by linarith:u≤1-v)]
         · rw[qh n,ke,←xs u (1-v) w.1,qm (by linarith:1-v≤u)]
       · rw[(f u l F).2.2 G,d,qm (by linarith:1-u≤2/3),
          qh (by linarith:(2/3:qa)≤v)]
         have aD:(1:qa)-2/3=1/3:=by norm_num
         rw[aD]
         have ab:1-v≤1/3:=by linarith
         rcases qv w.1 u with aq|ae
         · rw[qh aq,←xs (max (1/3) w.1) (1-v) w.1,qm (ab.trans (qp _ _)),xs,vQ]
         · rw[qo ae,xs (1/3) u,←xs u (1-v) w.1,kc u (1-v),xs (1-v) u w.1,qf ae,
            ←xs (1/3) (1-v) w.1,qm ab]
     · have W:max (1-v) (min v w.1)=min v w.1:=qf (ze (by linarith) (by linarith))
       have X : ¬min v w.1≤2/3:=kr.mpr (vA (by linarith) (by linarith));rw[W]
       have hR:a (m u w.1) (min v w.1)=min (min v w.1) (max (2/3) (1-m u w.1)):=by
        simp[a,K,X]
       have aC:max (1-a u v) (min (a u v) w.1)=min (a u v) w.1:=
        qf (ze (by linarith) (by linarith))
       rw[aC,hR,d];have g:max (2/3:qa) (1-m u w.1)=max (2/3) (1-u):=by
        rcases qv u (1/3) with G|G
        · rw[(f u l F).2.1 G]
        · rw[(f u l F).2.2 G,qm (by linarith [qp (1/3:qa) (min u w.1)]),
           qm (by linarith)]
       rw[g,xq,xq,jv (max (2/3) (1-u)) w.1]
   · linarith
   · have d:a u v=u:=by simp[a,F,hv,min_eq_left E]
     rw[d];have av:m u w.1=max (1-u) (min u w.1):=by
      dsimp[m];rw[(b u l Q).2.2 (by linarith)]
     have j:m v w.1=max (1-v) (min v w.1):=by
      dsimp[m];rw[(b v H M).2.2 (by linarith)]
     rw[av,j];by_cases k:w.1≤2/3
     · have n:max (1-u) (min u w.1)≤2/3:=q4 (by linarith) ((qR _ _).trans k)
       have J:max (1-v) (min v w.1)≤2/3:=q4 (by linarith) ((qR _ _).trans k)
       have hR:a (max (1-u) (min u w.1)) (max (1-v) (min v w.1)) =
        max (max (1-u) (min u w.1)) (max (1-v) (min v w.1)):=by simp[a,n,J]
       rw[hR,qh (by linarith:w.1≤u),qh (by linarith:w.1≤v)]
       exact(qm (q4 (z4 (by linarith)) (zT _ _))).symm
     · have n:max (1-u) (min u w.1)=min u w.1:=qf (ze (by linarith) (by linarith))
       have J:max (1-v) (min v w.1)=min v w.1:=qf (ze (by linarith) (by linarith))
       have aw : ¬min u w.1≤2/3:=kr.mpr (vA (by linarith) (by linarith))
       have ap : ¬min v w.1≤2/3:=kr.mpr (vA (by linarith) (by linarith))
       rw[n,J];simp only[a,aw,ap,↓reduceIte];exact(qo (min_le_min_right w.1 E)).symm
  rcases qv x.1 y.1 with al|au
  · exact a1 x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2 al
  · rw[A x.1 y.1,A (m x.1 w.1) (m y.1 w.1)]
    exact a1 y.1 x.1 y.2.1 y.2.2 x.2.1 x.2.2 au)
 have an : ¬zD vV:=fun hc=>by
  let t:qI:=⟨1/3,by norm_num,by norm_num⟩;have h:=qq qn (hc i0 t);dsimp[vV,i0,t] at h;norm_num at h
 exact⟨⟨a0▸ad.1.1,a0▸ad.1.2.1,⟨L,aj⟩,am,az⟩,an⟩
private noncomputable def z5 : zY 0 1 where
  toFun p :=
    let th (u : qa) : qa := min 1 (4 / 3 - u)
    let v := if p.1.1 ≤ 2 / 3 then
        if p.2.1 ≤ 2 / 3 then max p.1.1 p.2.1 else min p.2.1 (th p.1.1)
      else
        if p.2.1 ≤ 2 / 3 then min p.1.1 (th p.2.1) else min p.1.1 p.2.1
    ⟨v, by
      dsimp [v, th]; split_ifs
      · exact z4 p.1.2.1
      · exact ze p.2.2.1 (ze qx (by linarith))
      · exact ze p.1.2.1 (ze qx (by linarith))
      · exact ze p.1.2.1 p.2.2.1,
     by
      dsimp [v, th]; split_ifs
      · exact q4 p.1.2.2 p.2.2.2
      · exact qu p.2.2.2
      · exact qu p.1.2.2
      · exact qu p.1.2.2⟩
  continuous_toFun := by
    let D : jf :=
      { z := ⟨2 / 3, by norm_num, by norm_num⟩, e := i1, hz_pos := by norm_num,
        hze := by dsimp [i1]; norm_num,
        theta := { toFun := fun x => ⟨min 1 (4 / 3 - x.1),
                     ze (by norm_num) (by linarith [x.2.2]), ql _ _⟩
                   continuous_toFun := qi
                     (qe.min (qe.sub qc)) _ },
        htheta_anti := fun a b h => xQ _ (by linarith),
        htheta_zero := by dsimp; norm_num, htheta_z := by dsimp; norm_num,
        tSub := { toFun := fun q => ⟨min q.1.1 q.2.1, ze q.1.2.1 q.2.2.1,
                    qu q.1.2.2⟩
                  continuous_toFun := qi
                    ((qc.comp qD).min
                     (qc.comp qz)) _ },
        htSub_mon := ⟨fun a b c => qb (xq a.1 b.1 c.1),
          fun a => ⟨qb (qh a.2.2), qb (qo a.2.2)⟩⟩,
        htSub_abs := fun a => ⟨qb (qo a.2.1),
          qb (qh a.2.1)⟩ }
    refine (vn D).continuous.congr fun p => qb ?_
    change q2 D p.1 p.2 = _
    dsimp [q2, D, i1]; split_ifs with f d d
    · rfl
    · rw [qC ⟨2 / 3, by norm_num, by norm_num⟩ f]
    · rw [qC ⟨2 / 3, by norm_num, by norm_num⟩ d]
    · exact qh (qu p.1.2.2)
private noncomputable def zC : zY 0 1 where
  toFun p :=
    let v := if p.1.1 ≤ 2 / 3 then
        if p.2.1 ≤ 2 / 3 then max p.1.1 p.2.1 else min p.2.1 (max (2 / 3) (1 - p.1.1))
      else
        if p.2.1 ≤ 2 / 3 then min p.1.1 (min 1 (4 / 3 - p.2.1)) else 2 / 3
    ⟨v, by
      dsimp [v]; split_ifs
      · exact z4 p.1.2.1
      · exact ze p.2.2.1 (by linarith [qp (2 / 3 : qa) (1 - p.1.1)])
      · exact ze p.1.2.1 (ze qx (by linarith))
      · norm_num,
     by
      dsimp [v]; split_ifs
      · exact q4 p.1.2.2 p.2.2.2
      · exact qu p.2.2.2
      · exact qu p.1.2.2
      · norm_num⟩
  continuous_toFun := by
    let g1 (p : qI × qI) : qa := (jO p).1
    let f (p : qI × qI) : qa :=
      if p.1.1 ≤ 2 / 3 then g1 p else max (2 / 3) (min p.1.1 (4 / 3 - p.2.1))
    have j : ∀ p : qI × qI, f p =
        (if p.1.1 ≤ 2 / 3 then
          if p.2.1 ≤ 2 / 3 then max p.1.1 p.2.1 else min p.2.1 (max (2 / 3) (1 - p.1.1))
         else
          if p.2.1 ≤ 2 / 3 then min p.1.1 (min 1 (4 / 3 - p.2.1)) else (2 / 3 : qa)) := by
      intro p; dsimp only [f]
      by_cases b : p.1.1 ≤ 2 / 3
      · rw [qO b, qO b]; change (if p.1.1 ≤ 2 / 3 then _ else _) = _; rw [qO b]
      · rw [zL b, zL b]
        by_cases d : p.2.1 ≤ 2 / 3
        · rw [qO d]
          rcases qv 1 (4 / 3 - p.2.1) with h | h
          · rw [qo h, qo (p.1.2.2.trans h), qo p.1.2.2, qf (by linarith : (2 / 3 : qa) ≤ p.1.1)]
          · rw [qh h, qf (ze (by linarith) (by linarith))]
        · rw [zL d]; exact qm (qX (by linarith))
    have c : Continuous (fun p : qI × qI => p.1.1) :=
      qc.comp qD
    have o : Continuous (fun p : qI × qI => p.2.1) :=
      qc.comp qz
    have k : Continuous g1 := qc.comp jO.continuous
    have i : Continuous (fun p : qI × qI => max (2 / 3 : qa) (min p.1.1 (4 / 3 - p.2.1))) :=
      qe.max (c.min (qe.sub o))
    have u : ∀ p : qI × qI, p.1.1 = 2 / 3 →
        g1 p = max (2 / 3) (min p.1.1 (4 / 3 - p.2.1)) := fun p hp => by
      dsimp [g1, jO]; rw [hp, qO (qE _)]
      have y : max (2 / 3 : qa) (min (2 / 3) (4 / 3 - p.2.1)) = 2 / 3 :=
        qm (ql _ _)
      rw [y]; split_ifs with d
      · exact qm d
      · rw [qm (by norm_num)]; exact qh (by linarith)
    refine qi (Continuous.congr
      (zF.mpr fun p => ?_) j) _
    rcases vC p.1.1 (2 / 3) with s | a | n
    · exact (k.continuousAt (x := p)).congr
        ((c.continuousAt.eventually (je s)).mono fun q (r : q.1.1 < 2 / 3) => by
          dsimp [f]; rw [qO r.le])
    · rw [ContinuousAt, q7]; intro w g
      have t : f p = g1 p := by dsimp [f]; rw [qO a.le]
      have b := (q7.mp (k.continuousAt (x := p))) w g
      have d := (q7.mp (i.continuousAt (x := p))) w g
      rw [t]
      refine (b.and d).mono fun q ⟨m, l⟩ => ?_
      dsimp only [f]; split_ifs
      · exact m
      · dsimp only at l; rwa [← u p a] at l
    · exact (i.continuousAt (x := p)).congr
        ((c.continuousAt.eventually (v1 n)).mono fun q (r : 2 / 3 < q.1.1) => by
          dsimp [f]; rw [zL (kr.mpr r)])
private theorem kM : x7 z5 zC i0 i0 ∧ ¬ zD zC := by
 have hD : ∃D:jf,z5=vn D:=by
  refine⟨{
   z:=⟨2/3,by norm_num,by norm_num⟩,e:=i1,hz_pos:=by norm_num,
   hze:=by dsimp[i1];norm_num,
   theta := { toFun := fun x => ⟨min 1 (4 / 3 - x.1),
                ze (by norm_num) (by linarith [x.2.2]),ql _ _⟩
              continuous_toFun:=qi
                (qe.min (qe.sub qc)) _},
   htheta_anti:=fun u v h=>xQ _ (by linarith),
   htheta_zero:=by dsimp;norm_num,htheta_z:=by dsimp;norm_num,
   tSub := { toFun := fun q => ⟨min q.1.1 q.2.1, ze q.1.2.1 q.2.2.1,
               qu q.1.2.2⟩
             continuous_toFun:=qi
               ((qc.comp qD).min (qc.comp qz)) _},
   htSub_mon:=⟨fun u v w=>qb (xq u.1 v.1 w.1),fun u=>⟨qb (qh u.2.2),qb (qo u.2.2)⟩⟩,
   htSub_abs:=fun u=>⟨qb (qo u.2.1),qb (qh u.2.1)⟩},?_⟩
  ext p;change _=q2 _ p.1 p.2;dsimp[z5,q2,i1];split_ifs with V P P
  · rfl
  · rw[qC ⟨2/3,by norm_num,by norm_num⟩ V]
  · rw[qC ⟨2/3,by norm_num,by norm_num⟩ P]
  · exact(qh (qu p.1.2.2)).symm
 obtain⟨D,Z⟩:=hD;obtain⟨a2,_,_,_,_,_⟩:=zO D;let φ (u:qa):qa:=max (2/3) (1-u)
 let F (u:qa):qa:=min 1 (4/3-u);have k : ∀u:qa,2/3 ≤ φ u:=fun _=>qp _ _
 have f : ∀u:qa,u≤2/3→2/3≤F u:=fun _ hu=>ze (by norm_num) (by linarith)
 have W : ∀u v:qa,φ (max u v)=min (φ u) (φ v):=fun u v=>by
  rcases qv u v with h|h
  · rw[qf h,qh (jp _ (by linarith))]
  · rw[qm h,qo (jp _ (by linarith))]
 have O : ∀u v:qa,F (max u v)=min (F u) (F v):=fun u v=>by
  rcases qv u v with h|h
  · rw[qf h,qh (xQ _ (by linarith))]
  · rw[qm h,qo (xQ _ (by linarith))]
 have C : ∀a b:qI,(zC (a,b)).1 =if a.1≤2/3 then (if b.1≤2/3 then max a.1 b.1 else min b.1 (φ a.1))
  else (if b.1≤2/3 then min a.1 (F b.1) else 2/3):=fun _ _=>rfl
 have m : ∀a b:qI,a.1≤2/3→b.1≤2/3→(zC (a,b)).1=max a.1 b.1:=
  fun a b ha hb=>by rw[C,qO ha,qO hb]
 have d : ∀x y:qI,x.1≤2/3→2/3≤y.1 →
  (zC (x,y)).1=min y.1 (φ x.1):=fun x y j n=>by
  rw[C,qO j];split_ifs with h
  · have:y.1=2/3:=qZ h n;rw[this,qf j,qo (k x.1)]
  · rfl
 have c : ∀x y:qI,2/3≤x.1→y.1≤2/3 →
  (zC (x,y)).1=min x.1 (F y.1):=fun x y j n=>by
  rw[C];by_cases h:x.1≤2/3
  · rw[qO h,qO n]
    have:x.1=2/3:=qZ h j;rw[this,qm n,qo (f y.1 n)]
  · rw[zL h,qO n]
 have i : ∀x y:qI,2/3≤x.1→2/3≤y.1→(zC (x,y)).1=2/3:=by
  intro x y j n;rw[C];by_cases V:x.1≤2/3
  · rw[qO V]
    have X:x.1=2/3:=qZ V j;by_cases P:y.1≤2/3
    · rw[qO P];have R:y.1=2/3:=qZ P n;rw[X,R,vQ]
    · rw[zL P,X];dsimp[φ];rw[qm (by norm_num)];exact qh n
  · rw[zL V]
    by_cases P:y.1≤2/3
    · rw[qO P]
      have R:y.1=2/3:=qZ P n
      have Q:F (2/3)=2/3:=by dsimp[F];norm_num
      rw[R,Q];exact qh j
    · rw[zL P]
 have a3 : ∀x y w:qI,zC (zC (x,y),w) =zC (x,zC (y,w)):=fun x y w=>qb (by
  let xy:=zC (x,y);let yw:=zC (y,w);change (zC (xy,w)).1=(zC (x,yw)).1
  rcases qv x.1 (2/3) with j|j <;>
   rcases qv y.1 (2/3) with n|n <;>
   rcases qv w.1 (2/3) with hw|hw
  · have r:xy.1=max x.1 y.1:=m x y j n
    have o:yw.1=max y.1 w.1:=m y w n hw
    rw[m xy w (r.symm▸q4 j n) hw,m x yw j (o.symm▸q4 n hw),r,o,xs]
  · have r:xy.1=max x.1 y.1:=m x y j n
    have o:yw.1=min w.1 (φ y.1):=d y w n hw
    rw[d xy w (r.symm▸q4 j n) hw,d x yw j (o.symm▸ze hw (k y.1)),r,o,W,xq,jv (φ x.1)]
  · have r:xy.1=min y.1 (φ x.1):=d x y j n
    have o:yw.1=min y.1 (F w.1):=c y w n hw
    rw[c xy w (r.symm▸ze n (k x.1)) hw,d x yw j (o.symm▸ze n (f w.1 hw)),r,o,xq,xq,jv (φ x.1)]
  · have r:xy.1=min y.1 (φ x.1):=d x y j n
    have o:yw.1=2/3:=i y w n hw;rw[i xy w (r.symm▸ze n (k x.1)) hw,m x yw j o.le,o,qf j]
  · have r:xy.1=min x.1 (F y.1):=c x y j n
    have o:yw.1=max y.1 w.1:=m y w n hw
    rw[c xy w (r.symm▸ze j (f y.1 n)) hw,c x yw j (o.symm▸q4 n hw),r,o,O,xq]
  · have r:xy.1=min x.1 (F y.1):=c x y j n
    have o:yw.1=min w.1 (φ y.1):=d y w n hw
    rw[i xy w (r.symm▸ze j (f y.1 n)) hw,i x yw j (o.symm▸ze hw (k y.1))]
  · have r:xy.1=2/3:=i x y j n
    have o:yw.1=min y.1 (F w.1):=c y w n hw
    rw[m xy w r.le hw,r,qm hw,i x yw j (o.symm▸ze n (f w.1 hw))]
  · have r:xy.1=2/3:=i x y j n
    have o:yw.1=2/3:=i y w n hw
    rw[i xy w r.ge hw,i x yw j o.ge])
 have a5 : ∀x:qI,zC (i0,x)=x∧zC (x,i0)=x:=fun x=> ⟨qb (by
  rw[C];have h0:i0.1≤2/3:=by change (0:qa)≤2/3;norm_num
  rw[qO h0];split_ifs
  · exact qf x.2.1
  · dsimp[φ,i0];rw[sub_zero,qf (by norm_num)];exact qo x.2.2),
  qb (by
   rw[C];have h0:i0.1≤2/3:=by change (0:qa)≤2/3;norm_num
   by_cases j:x.1≤2/3
   · rw[qO j,qO h0];exact qm x.2.1
   · rw[zL j,qO h0];dsimp[F,i0]
     have ad:min (1:qa) (4/3-0)=1:=by norm_num
     rw[ad];exact qo x.2.2)⟩
 have S:zD z5:=Z▸a2.1.2.1
 have U : ∀a b:qI,(z5 (a,b)).1 =if a.1≤2/3 then (if b.1≤2/3 then max a.1 b.1 else min b.1 (F a.1))
  else (if b.1≤2/3 then min a.1 (F b.1) else min a.1 b.1):=fun _ _=>rfl
 have g : ∀x y:qI,2/3≤x.1→2/3≤y.1 →
  (z5 (x,y)).1=min x.1 y.1:=fun x y j n=>by
  rw[U]
  have Q:F (2/3)=2/3:=by dsimp[F];norm_num
  by_cases V:x.1≤2/3
  · rw[qO V];have X:x.1=2/3:=qZ V j
    by_cases P:y.1≤2/3
    · rw[qO P];have R:y.1=2/3:=qZ P n;rw[X,R,vQ,jw]
    · rw[zL P,X,Q,jv]
  · rw[zL V];by_cases P:y.1≤2/3
    · rw[qO P];have R:y.1=2/3:=qZ P n;rw[R,Q]
    · rw[zL P]
 have A : ∀x y:qI,x.1≤2/3→2/3≤y.1 →
  (z5 (x,y)).1=min y.1 (F x.1):=fun x y j n=>by
  rw[U,qO j];by_cases P:y.1≤2/3
  · rw[qO P];have R:y.1=2/3:=qZ P n;rw[R,qf j,qo (f x.1 j)]
  · rw[zL P]
 have H : ∀a b:qI,(2/3≤a.1∨2/3≤b.1)→2/3≤(zC (a,b)).1:=by
  intro a b ab;rcases qv a.1 (2/3) with ha|ha<;>rcases qv b.1 (2/3) with hb|hb
  · rw[m a b ha hb];rcases ab with h|h
    · exact h.trans (qp _ _)
    · exact h.trans (zT _ _)
  · rw[d a b ha hb];exact ze hb (k a.1)
  · rw[c a b ha hb];exact ze ha (f b.1 hb)
  · rw[i a b ha hb]
 have a8 : ∀x y w:qI,zC (x,z5 (y,w)) =z5 (zC (x,y),zC (x,w)):=fun x y w=>qb (by
  have T : ∀u v:qI,u.1≤v.1 →(zC (x,z5 (u,v))).1 =
   (z5 (zC (x,u),zC (x,v))).1:=fun u v L=>by
   rcases qv x.1 (2/3) with j|j
   · rcases qv u.1 (2/3) with hu|hu<;>rcases qv v.1 (2/3) with hv|hv
     · have V:(z5 (u,v)).1=v.1:=by
        dsimp[z5];rw[qO hu,qO hv,qf L]
       have K : ∀t:qI,t.1≤2/3→(zC (x,t)).1=max x.1 t.1:=fun t ht=>by
        exact m x t j ht
       have Y:z5 (u,v)=v:=qb V;rw[Y,K v hv];dsimp[z5]
       rw[qO (by rw[K u hu];exact q4 j hu),
        qO (by rw[K v hv];exact q4 j hv),K u hu,K v hv]
       exact(qf (jp x.1 L)).symm
     · have l:2/3≤(z5 (u,v)).1:=by
        rw[A u v hu hv];exact ze hv (f u.1 hu)
       have a1:(zC (x,u)).1=max x.1 u.1:=by
        exact m x u j hu
       have I:2/3≤(zC (x,v)).1:=by
        rw[d x v j hv];exact ze hv (k x.1)
       rw[d x _ j l,A u v hu hv,A _ _ (by rw[a1];exact q4 j hu) I,
        d x v j hv,a1,O]
       have a0:φ x.1≤F x.1:=q4 (ze (by norm_num) (by linarith))
        (ze (by linarith [x.2.1]) (by linarith))
       have V:min (φ x.1) (F x.1)=φ x.1:=qo a0
       rw[xq v.1 (F u.1) (φ x.1),xq v.1 (φ x.1) (min (F x.1) (F u.1)),
        ←xq (φ x.1) (F x.1) (F u.1),V,jv (F u.1) (φ x.1)]
     · have N:u=v:=qb (by linarith)
       subst N;have M:=H x u (z1 hu);have J:z5 (u,u)=u:=qb ((g u u hu hu).trans (jw _))
       rw[J,g _ _ M M,jw]
     · have s:z5 (u,v)=u:=qb ((g u v hu hv).trans (qo L))
       have E:2/3≤(zC (x,u)).1:=by
        rw[d x u j hu];exact ze hu (k x.1)
       have I:2/3≤(zC (x,v)).1:=by
        rw[d x v j hv];exact ze hv (k x.1)
       rw[s,g _ _ E I,d x u j hu,d x v j hv];exact(qo (min_le_min_right _ L)).symm
   · rcases qv u.1 (2/3) with hu|hu<;>rcases qv v.1 (2/3) with hv|hv
     · have s:z5 (u,v)=v:=qb (by
        dsimp[z5];rw[qO hu,qO hv,qf L])
       have E:2/3≤(zC (x,u)).1:=by
        rw[c x u j hu];exact ze j (f u.1 hu)
       have I:2/3≤(zC (x,v)).1:=by
        rw[c x v j hv];exact ze j (f v.1 hv)
       rw[s,g _ _ E I,c x u j hu,c x v j hv];exact(qh (xQ _ (xQ _ (by linarith)))).symm
     · have l:2/3≤(z5 (u,v)).1:=by
        rw[A u v hu hv];exact ze hv (f u.1 hu)
       have E:2/3≤(zC (x,u)).1:=by
        rw[c x u j hu];exact ze j (f u.1 hu)
       have af:=i x v j hv;rw[i x _ j l,g _ _ E (by linarith),af];exact(qh E).symm
     · have N:u=v:=qb (by linarith)
       subst N;have M:=H x u (z1 hu);have J:z5 (u,u)=u:=qb ((g u u hu hu).trans (jw _))
       rw[J,g _ _ M M,jw]
     · have l:2/3≤(z5 (u,v)).1:=by
        rw[g u v hu hv];exact ze hu hv
       rw[i x _ j l,g _ _ (by rw[i x u j hu]) (by rw[i x v j hv]),
        i x u j hu,i x v j hv,jw]
  rcases qv y.1 w.1 with ae|aa
  · exact T y w ae
  · rw[S y w,S (zC (x,y)) (zC (x,w))];exact T w y aa)
 have ac : ∀x y w:qI,zC (z5 (x,y),w) =z5 (zC (x,w),zC (y,w)):=fun x y w=>qb (by
  have T : ∀u v:qI,u.1≤v.1 →(zC (z5 (u,v),w)).1 =
   (z5 (zC (u,w),zC (v,w))).1:=fun u v L=>by
   rcases qv w.1 (2/3) with hw|hw
   · rcases qv u.1 (2/3) with hu|hu<;>rcases qv v.1 (2/3) with hv|hv
     · have s:z5 (u,v)=v:=qb (by
        dsimp[z5];rw[qO hu,qO hv,qf L])
       have K : ∀t:qI,t.1≤2/3→(zC (t,w)).1=max t.1 w.1:=fun t ht=>by
        exact m t w ht hw
       rw[s,K v hv];dsimp[z5]
       rw[qO (by rw[K u hu];exact q4 hu hw),
        qO (by rw[K v hv];exact q4 hv hw),K u hu,K v hv]
       exact(qf (max_le_max_right w.1 L)).symm
     · have l:2/3≤(z5 (u,v)).1:=by
        rw[A u v hu hv];exact ze hv (f u.1 hu)
       have a4:(zC (u,w)).1=max u.1 w.1:=by
        exact m u w hu hw
       have G:2/3≤(zC (v,w)).1:=by
        rw[c v w hv hw];exact ze hv (f w.1 hw)
       rw[c _ w l hw,A u v hu hv,A _ _ (by rw[a4];exact q4 hu hw) G,
        c v w hv hw,a4,O,
        xq v.1 (F u.1) (F w.1),xq v.1 (F w.1) (min (F u.1) (F w.1)),
        min_left_comm (F w.1) (F u.1) (F w.1),jw]
     · have N:u=v:=qb (by linarith)
       subst N;have M:=H u w (zA hu);have J:z5 (u,u)=u:=qb ((g u u hu hu).trans (jw _))
       rw[J,g _ _ M M,jw]
     · have s:z5 (u,v)=u:=qb ((g u v hu hv).trans (qo L))
       have B:2/3≤(zC (u,w)).1:=by
        rw[c u w hu hw];exact ze hu (f w.1 hw)
       have G:2/3≤(zC (v,w)).1:=by
        rw[c v w hv hw];exact ze hv (f w.1 hw)
       rw[s,g _ _ B G,c u w hu hw,c v w hv hw];exact(qo (min_le_min_right _ L)).symm
   · rcases qv u.1 (2/3) with hu|hu<;>rcases qv v.1 (2/3) with hv|hv
     · have s:z5 (u,v)=v:=qb (by
        dsimp[z5];rw[qO hu,qO hv,qf L])
       have B:2/3≤(zC (u,w)).1:=by
        rw[d u w hu hw];exact ze hw (k u.1)
       have G:2/3≤(zC (v,w)).1:=by
        rw[d v w hv hw];exact ze hw (k v.1)
       rw[s,g _ _ B G,d u w hu hw,d v w hv hw];exact(qh (xQ _ (jp _ (by linarith)))).symm
     · have l:2/3≤(z5 (u,v)).1:=by
        rw[A u v hu hv];exact ze hv (f u.1 hu)
       have B:2/3≤(zC (u,w)).1:=by
        rw[d u w hu hw];exact ze hw (k u.1)
       rw[i _ w l hw,g _ _ B (by rw[i v w hv hw]),
        i v w hv hw]
       exact(qh B).symm
     · have N:u=v:=qb (by linarith)
       subst N;have M:=H u w (zA hu);have J:z5 (u,u)=u:=qb ((g u u hu hu).trans (jw _))
       rw[J,g _ _ M M,jw]
     · have l:2/3≤(z5 (u,v)).1:=by
        rw[g u v hu hv];exact ze hu hv
       rw[i _ w l hw,g _ _ (by rw[i u w hu hw]) (by rw[i v w hv hw]),
        i u w hu hw,i v w hv hw,jw]
  rcases qv x.1 y.1 with a6|a7
  · exact T x y a6
  · rw[S x y,S (zC (x,w)) (zC (y,w))];exact T y x a7)
 have a9 : ¬zD zC:=fun hc=>by
  let t:qI:=⟨1/3,by norm_num,by norm_num⟩;have h:=qq qn (hc t i1);dsimp[zC,t,i1] at h;norm_num at h
 exact⟨⟨Z▸a2.1.1,S,⟨a3,a5⟩,a8,ac⟩,a9⟩
private theorem vq (a b : qa) (d c : zY a b) : dist (qk (xN a b) d) (qk (xN a b) c) = dist d c := by
 have i : ∀u v:zY a b,dist (qk (xN a b) u) (qk (xN a b) v)≤dist u v:=fun u v=>
  (zc xB).mpr fun p=>by
   let q:=((xN a b).symm p.1,(xN a b).symm p.2);change |(a+b-(u q).1)-(a+b-(v q).1)| ≤ dist u v
   have j:(a+b-(u q).1)-(a+b-(v q).1) = -((u q).1-(v q).1):=by ring
   rw[j,abs_neg];exact qT (f:=u) (g:=v) q
 refine qZ (i d c) ?_
 have k:=i (qk (xN a b) d) (qk (xN a b) c)
 have h : ∀u:zY a b,qk (xN a b) (qk (xN a b) u)=u:=fun u=>zn (xN a b) u;rwa[h d,h c] at k
private theorem v0 {a b : qa} (u : qd a b) : zI {m : zY a b | qK m u} := by
 have c : ∀p:qd a b×qd a b,Continuous (fun m:zY a b=>m p):=fun p=>xw p
 have hassoc:zI {m:zY a b | ∀x y z,m (m (x,y),z)=m (x,m (y,z))}:=by
  have:{m:zY a b | ∀x y z,m (m (x,y),z)=m (x,m (y,z))} =⋂ (x:qd a b) (y:qd a b) (z:qd a b),
   {m:zY a b|m (m (x,y),z)=m (x,m (y,z))}:=by ext;simp only[mem_iInter];rfl
  rw[this];refine vK fun x=>vK fun y=>vK fun z=> jn ?_ ?_
  · exact continuous_eval.comp (zP.prodMk ((c (x,y)).prodMk qe))
  · exact continuous_eval.comp (zP.prodMk (qe.prodMk (c (y,z))))
 have d:zI {m:zY a b | ∀x,m (u,x)=x∧m (x,u)=x}:=by
  have:{m:zY a b | ∀x,m (u,x)=x∧m (x,u)=x} =⋂ x:qd a b,
   ({m:zY a b|m (u,x)=x}∩{m:zY a b|m (x,u)=x}):=by ext;simp
  rw[this];exact vK fun x=> (jn (c (u,x)) qe).inter (jn (c (x,u)) qe)
 exact hassoc.inter d
private theorem jU (a b : qa) : zI {m : zY a b | zD m} := by
 have:{m:zY a b|zD m} =
  ⋂ (x:qd a b) (y:qd a b),{m:zY a b|m (x,y)=m (y,x)}:=by ext;simp only[zD,mem_iInter];rfl
 rw[this];exact vK fun x=>vK fun y=> jn (xw (x,y)) (xw (y,x))
private theorem j9 {a b : qa} (z : qd a b) : zI {m : zY a b | qA m z} := by
 have:{m:zY a b|qA m z} =⋂ x:qd a b,
  ({m:zY a b|m (z,x)=z}∩{m:zY a b|m (x,z)=z}):=by ext;simp only[qA,mem_iInter,mem_inter_iff];rfl
 rw[this];exact vK fun x=> (jn (xw (z,x)) qe).inter (jn (xw (x,z)) qe)
private theorem vk {a b : qa} (z u : qd a b) : zI {p : zY a b × zY a b | x7 p.1 p.2 z u} := by
 have f:zI {p:zY a b×zY a b|qK p.1 z}:=(v0 z).preimage qD
 have h:zI {p:zY a b×zY a b|zD p.1}:=(jU a b).preimage qD
 have g:zI {p:zY a b×zY a b|qK p.2 u}:=(v0 u).preimage qz
 have d:zI {p:zY a b×zY a b | ∀x y w,p.2 (x,p.1 (y,w))=p.1 (p.2 (x,y),p.2 (x,w))}:=by
  have:{p:zY a b×zY a b | ∀x y w,p.2 (x,p.1 (y,w))=p.1 (p.2 (x,y),p.2 (x,w))} =
   ⋂ (x:qd a b) (y:qd a b) (w:qd a b),
    {p:zY a b×zY a b|p.2 (x,p.1 (y,w))=p.1 (p.2 (x,y),p.2 (x,w))}:=by
   ext;simp only[mem_iInter];rfl
  rw[this];refine vK fun x=>vK fun y=>vK fun w=> jn ?_ ?_
  · exact continuous_eval.comp (qz.prodMk (qe.prodMk ((xw (y,w)).comp qD)))
  · exact continuous_eval.comp (qD.prodMk (((xw (x,y)).comp qz).prodMk ((xw (x,w)).comp qz)))
 have c:zI {p:zY a b×zY a b | ∀x y w,p.2 (p.1 (x,y),w)=p.1 (p.2 (x,w),p.2 (y,w))}:=by
  have:{p:zY a b×zY a b | ∀x y w,p.2 (p.1 (x,y),w)=p.1 (p.2 (x,w),p.2 (y,w))} =
   ⋂ (x:qd a b) (y:qd a b) (w:qd a b),
    {p:zY a b×zY a b|p.2 (p.1 (x,y),w)=p.1 (p.2 (x,w),p.2 (y,w))}:=by
   ext;simp only[mem_iInter];rfl
  rw[this];refine vK fun x=>vK fun y=>vK fun w=> jn ?_ ?_
  · exact continuous_eval.comp (qz.prodMk (((xw (x,y)).comp qD).prodMk qe))
  · exact continuous_eval.comp (qD.prodMk (((xw (x,w)).comp qz).prodMk ((xw (y,w)).comp qz)))
 exact f.inter (h.inter (g.inter (d.inter c)))
private theorem jQ {a b : qa} (z u : qd a b) : zI {p : zY a b × zY a b | xd p.1 p.2 z u} :=
 (vk z u).inter ((j9 z).preimage qz)
private noncomputable def zx (m : zY 0 1) (s x y : qI) : qa :=
  if min x.1 y.1 ≤ 1 - s.1 then max x.1 y.1
  else (1 - s.1) + s.1 *
    (m (qg ((x.1 - (1 - s.1)) / s.1), qg ((y.1 - (1 - s.1)) / s.1))).1
private theorem Qd (m : zY 0 1) (s x y : qI) : zx m s x y ∈ qd (0 : qa) 1 := by
 dsimp[zx];split_ifs with h
 · exact⟨z4 x.2.1,q4 x.2.2 y.2.2⟩
 · have a:=(m (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2
   exact⟨vy (zo.mpr s.2.2) (zk s.2.1 a.1),
    by linarith [zr s.2.1 a.2]⟩
private theorem jI {m : zY 0 1} (b : ∀ x, m (i0, x) = x ∧ m (x, i0) = x)
 {s x y : qI} (f : 0 < s.1) (a : min x.1 y.1 = 1 - s.1) : (1 - s.1) + s.1 *
 (m (qg ((x.1 - (1 - s.1)) / s.1), qg ((y.1 - (1 - s.1)) / s.1))).1 = max x.1 y.1 := by
 have h:qg 0=i0:=qb (by simp[qg,i0]);rcases min_choice x.1 y.1 with hx|hy
 · have g:x.1=1-s.1:=hx.symm.trans a
   have c:1-s.1≤y.1:=a▸qR x.1 y.1
   have j:(y.1-(1-s.1))/s.1∈qd (0:qa) 1:=⟨qV (zo.mpr c) f.le,(zW f).mpr (by linarith [y.2.2])⟩
   rw[g,xP,zero_div,h,(b _).1,qr j,mul_div_cancel₀ _ f.ne',xK,qf c]
 · have i:y.1=1-s.1:=hy.symm.trans a
   have d:1-s.1≤x.1:=a▸ql x.1 y.1
   have j:(x.1-(1-s.1))/s.1∈qd (0:qa) 1:=⟨qV (zo.mpr d) f.le,(zW f).mpr (by linarith [x.2.2])⟩
   rw[i,xP,zero_div,h,(b _).2,qr j,mul_div_cancel₀ _ f.ne',xK,qm d]
private theorem kn {m : zY 0 1} (g : ∀ x, m (i0, x) = x ∧ m (x, i0) = x) :
 Continuous (fun q : {s : qI // 0 < s.1} × (qI × qI) => zx m q.1.1 q.2.1 q.2.2) := by
 have a:Continuous (fun q:{s:qI // 0<s.1}×(qI×qI)=>q.1.1.1):=qc.comp (qc.comp qD)
 have d:Continuous (fun q:{s:qI // 0<s.1}×(qI×qI)=>q.2.1.1):=qc.comp (qD.comp qz)
 have f:Continuous (fun q:{s:qI // 0<s.1}×(qI×qI)=>q.2.2.1):=qc.comp (qz.comp qz);have h:=d.max f
 have c:Continuous (fun _:{s:qI // 0<s.1}×(qI×qI)=>(1:qa)):=qe
 have k:=qU.comp ((d.sub (c.sub a)).div a fun q=>q.1.2.ne')
 have n:=qU.comp ((f.sub (c.sub a)).div a fun q=>q.1.2.ne')
 have j:=(c.sub a).add (a.mul (qc.comp (m.continuous.comp (k.prodMk n))))
 have b:=(d.min f).sub (c.sub a);rw[zF];intro q
 rcases vC (min q.2.1.1 q.2.2.1-(1-q.1.1.1)) 0 with l|h0|t
 · exact(h.continuousAt (x:=q)).congr
    ((b.continuousAt.eventually (je l)).mono
     fun r (y:min r.2.1.1 r.2.2.1-(1-r.1.1.1)<0)=>by
      dsimp[zx];rw[qO (by linarith)])
 · have o:=jI g q.1.2 (sub_eq_zero.mp h0)
   rw[ContinuousAt,q7];intro w i;have u:zx m q.1.1 q.2.1 q.2.2=max q.2.1.1 q.2.2.1:=by
    dsimp[zx];rw[qO (by linarith)]
   have A:=(q7.mp (h.continuousAt (x:=q))) w i;have B:=(q7.mp (j.continuousAt (x:=q))) w i
   refine(A.and B).mono fun r ⟨v,p⟩=> ?_
   rw[u];dsimp only[zx];split_ifs
   · exact v
   · exact o▸p
 · exact(j.continuousAt (x:=q)).congr
    ((b.continuousAt.eventually (v1 t)).mono
     fun r (y:0<min r.2.1.1 r.2.2.1-(1-r.1.1.1))=>by
      dsimp[zx];rw[zL (by linarith)])
private noncomputable def qw (m : zY 0 1) (s : qI) : zY 0 1 where
  toFun p :=
    @ite _ ((∀ x, m (i0, x) = x ∧ m (x, i0) = x) ∧ 0 < s.1) (qY _)
      ⟨zx m s p.1 p.2, Qd m s p.1 p.2⟩ (qW p)
  continuous_toFun := by
    by_cases h : (∀ x, m (i0, x) = x ∧ m (x, i0) = x) ∧ 0 < s.1
    · refine (qi ((kn h.1).comp
        (Continuous.prodMk_right (⟨s, h.2⟩ : {s : qI // 0 < s.1}))) _).congr fun p => (qO h).symm
    · exact qW.continuous.congr fun p => (zL h).symm
private theorem xh : (∀ m : zY 0 1, qw m i0 = qW) ∧ (∀ m : zY 0 1, qK m i0 → qw m i1 = m) ∧
 (∀ s : qI, qw qW s = qW) ∧ (∀ m : zY 0 1, ∀ s : qI, dist (qw m s) qW ≤ s.1) ∧
 (∀ n l : zY 0 1, qK n i0 → qK l i0 → ∀ s : qI, dist (qw n s) (qw l s) ≤ s.1 * dist n l) ∧
 (∀ m : zY 0 1, ∀ s : qI, qK m i0 → qK (qw m s) i0) ∧
 (∀ m : zY 0 1, ∀ s : qI, qK m i0 → zD m → zD (qw m s)) ∧
 (∀ m : zY 0 1, ∀ s : qI, qK m i0 → qA m i1 → qA (qw m s) i1) ∧
 (∀ m : zY 0 1, ∀ s : qI, qK m i0 → (∀ x, m (x, x) = x) → ∀ x, qw m s (x, x) = x) ∧
 zd (fun p : zY 0 1 × qI => qw p.1 p.2) ({m : zY 0 1 | qK m i0} ×ˢ Set.univ) := by
 have c : ∀m:zY 0 1,qK m i0 → ∀s:qI,0<s.1 → ∀x y:qI,
  (qw m s (x,y)).1=zx m s x y:=fun m k s hs x y=>by
  have h:(∀z,m (i0,z)=z∧m (z,i0)=z)∧0<s.1:=⟨k.2,hs⟩;change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO h]
 have u : ∀m:zY 0 1,qw m i0=qW:=fun m=>by
  ext p;dsimp[qw];rw[zL (fun h=>lt_irrefl (0:qa) h.2)]
 have a8 : ∀m:zY 0 1,qK m i0→qw m i1=m:=fun m k=>by
  ext⟨x,y⟩;rw[c m k i1 vt x y];dsimp only[zx];have a6:i1.1=1:=rfl;rw[a6,xP];split_ifs with h
  · rcases min_choice x.1 y.1 with hx|hy
    · have a9:x=i0:=qb (qZ (hx▸h) x.2.1);rw[a9,(k.2 y).1];exact qf y.2.1
    · have ab:y=i0:=qb (qZ (hy▸h) y.2.1);rw[ab,(k.2 x).2];exact qm x.2.1
  · simp[zu]
 have a1 : ∀s:qI,qw qW s=qW:=fun s=>by
  rcases q3 s.2.1 with q|hs
  · rw[show s=i0 from qb q.symm,u]
  · ext⟨x,y⟩;rw[c qW xx s hs x y]
    dsimp[zx];split_ifs with h
    · rfl
    · have W:=qH h
      have a2:(x.1-(1-s.1))/s.1∈qd (0:qa) 1:=⟨qV (by linarith [ql x.1 y.1]) hs.le,
       (zW hs).mpr (by linarith [x.2.2])⟩
      have a5:(y.1-(1-s.1))/s.1∈qd (0:qa) 1:=⟨qV (by linarith [qR x.1 y.1]) hs.le,
       (zW hs).mpr (by linarith [y.2.2])⟩
      rw[qr a2,qr a5];dsimp[qW];rcases qv x.1 y.1 with t|a3
      · rw[qf (zf (by linarith) hs.le),qf t,
         mul_div_cancel₀ _ hs.ne',xK]
      · rw[qm (zf (by linarith) hs.le),qm a3,
         mul_div_cancel₀ _ hs.ne',xK]
 have B : ∀m:zY 0 1,∀s:qI,dist (qw m s) qW≤s.1:=fun m s=>
  (zc s.2.1).mpr fun⟨x,y⟩=>by
   change |(qw m s (x,y)).1-max x.1 y.1| ≤ s.1;by_cases h:(∀z,m (i0,z)=z∧m (z,i0)=z)∧0<s.1
   · have Q:(qw m s (x,y)).1=zx m s x y:=by
      change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO h]
     rw[Q];dsimp only[zx];split_ifs with aa
     · rw[xP,x5];exact s.2.1
     · have W:=qH aa
       have ac:1-s.1≤max x.1 y.1∧max x.1 y.1≤1:=
        ⟨W.le.trans ((ql _ _).trans (qp _ _)),q4 x.2.2 y.2.2⟩
       have Q:=(m (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2
       rw[jq];constructor <;>
        linarith [zk s.2.1 Q.1,zr s.2.1 Q.2]
   · have Q:(qw m s (x,y)).1=max x.1 y.1:=by
      change (@ite _ _ (qY _) _ _:qI).1=_;rw[zL h];rfl
     rw[Q,xP,x5];exact s.2.1
 have H : ∀n l:zY 0 1,qK n i0→qK l i0 → ∀s:qI,dist (qw n s) (qw l s)≤s.1*dist n l:=fun n l K L s=>
  (zc (zk s.2.1 xB)).mpr fun⟨x,y⟩=>by
   rcases q3 s.2.1 with q|hs
   · have M:s=i0:=qb q.symm;rw[M,u,u,dist_self];exact zk i0.2.1 xB
   · change |(qw n s (x,y)).1-(qw l s (x,y)).1| ≤ s.1*dist n l
     rw[c n K s hs x y,c l L s hs x y];dsimp[zx];split_ifs
     · rw[xP,x5];exact zk s.2.1 xB
     · have a4 : ∀a b:qa,(1-s.1+s.1*a)-(1-s.1+s.1*b)=s.1*(a-b):=
        fun a b=>by ring
       rw[a4,abs_mul,jl hs];exact zZ (qT (f:=n) (g:=l) _) hs.le
 have d : ∀m:zY 0 1,qK m i0 → ∀s:qI,0<s.1 → ∀x y:qI,1-s.1≤x.1→1-s.1≤y.1 →zx m s x y=(1-s.1)+s.1 *
  (m (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).1 ∧
  1-s.1≤zx m s x y:=fun m k s hs x y hx hy=>by
  refine⟨?_,?_⟩
  · dsimp[zx];split_ifs with h
    · exact(jI k.2 hs (qZ h (ze hx hy))).symm
    · rfl
  · dsimp[zx];split_ifs with h
    · exact hx.trans (qp _ _)
    · linarith [zk hs.le (m (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2.1]
 have X : ∀m:zY 0 1,∀s:qI,qK m i0→qK (qw m s) i0:=by
  intro m s k;rcases q3 s.2.1 with q|hs
  · rw[show s=i0 from qb q.symm,u];exact xx
  · refine⟨fun x y z=>qb ?_,fun x=>⟨qb ?_,qb ?_⟩⟩
    · rw[c m k s hs _ z,c m k s hs x _]
      rcases qv (1-s.1) x.1 with hx|hx <;>
       rcases qv (1-s.1) y.1 with hy|hy <;>
       rcases qv (1-s.1) z.1 with hz|hz
      · have w:1-s.1≤(qw m s (x,y)).1:=by
         rw[c m k s hs x y];exact(d m k s hs x y hx hy).2
        have v:1-s.1≤(qw m s (y,z)).1:=by
         rw[c m k s hs y z];exact(d m k s hs y z hy hz).2
        rw[(d m k s hs _ z w hz).1,(d m k s hs x _ hx v).1]
        have Y:qg (((qw m s (x,y)).1-(1-s.1))/s.1) =
         m (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1)):=by
         rw[c m k s hs x y,(d m k s hs x y hx hy).1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
        have V:qg (((qw m s (y,z)).1-(1-s.1))/s.1) =
         m (qg ((y.1-(1-s.1))/s.1),qg ((z.1-(1-s.1))/s.1)):=by
         rw[c m k s hs y z,(d m k s hs y z hy hz).1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
        rw[Y,V,k.1]
      · have w:1-s.1≤(qw m s (x,y)).1:=by
         rw[c m k s hs x y];exact(d m k s hs x y hx hy).2
        have A:qw m s (y,z)=y:=qb (by
         rw[c m k s hs y z];dsimp[zx]
         rw[qO (qX hz),qm (hz.trans hy)])
        rw[A];dsimp[zx];rw[qO (qX hz),qm (hz.trans w),c m k s hs x y];rfl
      · have t:qw m s (x,y)=x:=qb (by
         rw[c m k s hs x y];dsimp[zx]
         rw[qO (qX hy),qm (hy.trans hx)])
        have A:qw m s (y,z)=z:=qb (by
         rw[c m k s hs y z];dsimp[zx]
         rw[qO (qu hy),qf (hy.trans hz)])
        rw[t,A]
      · have t:qw m s (x,y)=x:=qb (by
         rw[c m k s hs x y];dsimp[zx]
         rw[qO (qX hy),qm (hy.trans hx)])
        have v:(qw m s (y,z)).1≤1-s.1:=by
         rw[c m k s hs y z];dsimp[zx];rw[qO (qu hy)];exact q4 hy hz
        rw[t];dsimp[zx];rw[qO (qX hz),qO (qX v),qm (hz.trans hx),qm (v.trans hx)]
      · have t:qw m s (x,y)=y:=qb (by
         rw[c m k s hs x y];dsimp[zx]
         rw[qO (qu hx),qf (hx.trans hy)])
        have v:1-s.1≤(qw m s (y,z)).1:=by
         rw[c m k s hs y z];exact(d m k s hs y z hy hz).2
        rw[t];dsimp[zx];rw[qO (qu hx),qf (hx.trans v),c m k s hs y z];rfl
      · have t:qw m s (x,y)=y:=qb (by
         rw[c m k s hs x y];dsimp[zx]
         rw[qO (qu hx),qf (hx.trans hy)])
        have A:qw m s (y,z)=y:=qb (by
         rw[c m k s hs y z];dsimp[zx]
         rw[qO (qX hz),qm (hz.trans hy)])
        rw[t,A];dsimp[zx];rw[qO (qX hz),qO (qu hx),qm (hz.trans hy),qf (hx.trans hy)]
      · have w:(qw m s (x,y)).1≤1-s.1:=by
         rw[c m k s hs x y];dsimp[zx];rw[qO (qu hx)];exact q4 hx hy
        have A:qw m s (y,z)=z:=qb (by
         rw[c m k s hs y z];dsimp[zx]
         rw[qO (qu hy),qf (hy.trans hz)])
        rw[A];dsimp[zx];rw[qO (qu w),qO (qu hx),qf (w.trans hz),qf (hx.trans hz)]
      · have w:(qw m s (x,y)).1=max x.1 y.1:=by
         rw[c m k s hs x y];dsimp[zx];rw[qO (qu hx)]
        have v:(qw m s (y,z)).1=max y.1 z.1:=by
         rw[c m k s hs y z];dsimp[zx];rw[qO (qu hy)]
        dsimp[zx];rw[qO (qX hz),qO (qu hx),w,v,xs]
    · rw[c m k s hs i0 x];dsimp[zx,i0];rw[qO (qu (zo.mpr s.2.2)),qf x.2.1]
    · rw[c m k s hs x i0];dsimp[zx,i0];rw[qO (qX (zo.mpr s.2.2)),qm x.2.1]
 have P : ∀m s,qK m i0→zD m→zD (qw m s):=fun m s k hc x y=>by
  rcases q3 s.2.1 with q|hs
  · rw[show s=i0 from qb q.symm,u];exact vJ x y
  · apply qb;rw[c m k s hs x y,c m k s hs y x];dsimp[zx];rw[jv y.1 x.1,kc y.1 x.1,hc]
 have a0 : ∀m s,qK m i0→qA m i1→qA (qw m s) i1:=
  fun m s k hz x=>by
   rcases q3 s.2.1 with q|hs
   · rw[show s=i0 from qb q.symm,u];exact xa x
   · have T:qg ((1-(1-s.1))/s.1)=i1:=qb (by
      rw[ke,kH hs.ne',qr ⟨qx,qE 1⟩];rfl)
     refine⟨qb ?_,qb ?_⟩
     · rw[c m k s hs i1 x];dsimp[zx];split_ifs
       · exact qm x.2.2
       · change 1-s.1+s.1*(m (qg ((1-(1-s.1))/s.1),_)).1=1;rw[T,(hz _).1];change 1-s.1+s.1*1=1;ring
     · rw[c m k s hs x i1];dsimp[zx];split_ifs
       · exact qf x.2.2
       · change 1-s.1+s.1*(m (_,qg ((1-(1-s.1))/s.1))).1=1;rw[T,(hz _).2];change 1-s.1+s.1*1=1;ring
 have I : ∀m s,qK m i0→(∀x,m (x,x)=x) →
  ∀x,qw m s (x,x)=x:=fun m s k hi x=>by
  rcases q3 s.2.1 with q|hs
  · rw[show s=i0 from qb q.symm,u];exact qb (vQ _)
  · apply qb;rw[c m k s hs x x];dsimp[zx];split_ifs with h
    · exact vQ _
    · rw[jw] at h
      have hq:(x.1-(1-s.1))/s.1∈qd (0:qa) 1:=
       ⟨qV (by linarith) hs.le,(zW hs).mpr (by linarith [x.2.2])⟩
      rw[hi,qr hq];dsimp;rw[mul_div_cancel₀ _ hs.ne',xK]
 have O:zd (fun p:zY 0 1×qI=>qw p.1 p.2)
  ({m:zY 0 1|qK m i0}×ˢSet.univ):=by
  rintro⟨i,j⟩ ⟨o,_⟩;rw[ContinuousWithinAt,vB];intro G N;rcases q3 j.2.1 with q|r
  · have M:j=i0:=qb q.symm
    rw[M,u];refine⟨G,N,fun⟨m,s⟩ _ hd=> ?_⟩
    have J:s.1<G:=by
     have : |s.1-0| < G:=(zT _ _).trans_lt hd;rwa[sub_zero,zi s.2.1] at this
    exact(B m s).trans_lt J
  · let Spos:={s:qI // 0<s.1}
    let cur:=ContinuousMap.curry (⟨_,kn o.2⟩:C(Spos×(qI×qI),qa))
    obtain⟨D,F,U⟩:=vR.mp (cur.continuous.continuousAt (x:=⟨j,r⟩)) (G/2) (x4 N)
    let δ:=min (G/2) (min (j.1/2) D);refine⟨δ,vA (x4 N) (vA (x4 r) F),fun⟨m,s⟩ ⟨k,_⟩ hd=> ?_⟩
    have a7:dist m i<G/2:=((qp _ _).trans_lt hd).trans_le (ql _ _)
    have Z : |s.1-j.1| < j.1/2:=((zT _ _).trans_lt hd).trans_le ((qR _ _).trans (ql _ _))
    have R : |s.1-j.1| < D:=((zT _ _).trans_lt hd).trans_le ((qR _ _).trans (qR _ _))
    have E:0<s.1:=by linarith [(jr.mp Z).1]
    have h1:dist (qw m s) (qw i s)<G/2:=(H m i k o s).trans_lt ((zE xB s.2.2).trans_lt a7)
    have h2:dist (qw i s) (qw i j)<G/2:=by
     have hc:=U (x:=⟨s,E⟩) R;have S:dist (qw i s) (qw i j)=dist (cur ⟨s,E⟩) (cur ⟨j,r⟩):=by
      apply qZ
      · exact(zc xB).mpr fun p=>by
         change |(qw i s p).1-(qw i j p).1| ≤ _;rw[c i o s E p.1 p.2,c i o j r p.1 p.2]
         exact qT (f:=cur ⟨s,E⟩) (g:=cur ⟨j,r⟩) p
      · exact(zc xB).mpr fun p=>by
         change |zx i s p.1 p.2-zx i j p.1 p.2| ≤ _;rw[←c i o s E p.1 p.2,←c i o j r p.1 p.2]
         exact qT (f:=qw i s) (g:=qw i j) p
     rwa[S]
    linarith [dist_triangle (qw m s) (qw i s) (qw i j)]
 exact⟨u,a8,a1,B,H,X,P,a0,I,O⟩
private noncomputable def vr (a : zY 0 1) (s x y : qI) : qa :=
  if min x.1 y.1 ≤ 1 - s.1 then min x.1 y.1
  else (1 - s.1) + s.1 *
    (a (qg ((x.1 - (1 - s.1)) / s.1), qg ((y.1 - (1 - s.1)) / s.1))).1
private theorem Qf (a : zY 0 1) (s x y : qI) : vr a s x y ∈ qd (0 : qa) 1 := by
 dsimp[vr];split_ifs
 · exact⟨ze x.2.1 y.2.1,qu x.2.2⟩
 · have b:=(a (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2
   exact⟨vy (zo.mpr s.2.2) (zk s.2.1 b.1),
    by linarith [zr s.2.1 b.2]⟩
private theorem kE {c : zY 0 1} (d : qA c i0) {s x y : qI} (a : min x.1 y.1 = 1 - s.1) :
 (1 - s.1) + s.1 * (c (qg ((x.1 - (1 - s.1)) / s.1), qg ((y.1 - (1 - s.1)) / s.1))).1 =
 min x.1 y.1 := by
 have b:qg 0=i0:=qb (by simp[qg,i0]);rw[a];rcases min_choice x.1 y.1 with hx|hy
 · rw[hx.symm.trans a,xP,zero_div,b,(d _).1];change 1-s.1+s.1*0=_;ring
 · rw[hy.symm.trans a,xP,zero_div,b,(d _).2];change 1-s.1+s.1*0=_;ring
private theorem km {d : zY 0 1} (w : qA d i0) :
 Continuous (fun q : {s : qI // 0 < s.1} × (qI × qI) => vr d q.1.1 q.2.1 q.2.2) := by
 have a:Continuous (fun q:{s:qI // 0<s.1}×(qI×qI)=>q.1.1.1):=qc.comp (qc.comp qD)
 have f:Continuous (fun q:{s:qI // 0<s.1}×(qI×qI)=>q.2.1.1):=qc.comp (qD.comp qz)
 have g:Continuous (fun q:{s:qI // 0<s.1}×(qI×qI)=>q.2.2.1):=qc.comp (qz.comp qz);have h:=f.min g
 have c:Continuous (fun _:{s:qI // 0<s.1}×(qI×qI)=>(1:qa)):=qe
 have k:=qU.comp ((f.sub (c.sub a)).div a fun q=>q.1.2.ne')
 have m:=qU.comp ((g.sub (c.sub a)).div a fun q=>q.1.2.ne')
 have j:=(c.sub a).add (a.mul (qc.comp (d.continuous.comp (k.prodMk m))))
 have b:=(f.min g).sub (c.sub a);rw[zF];intro q
 rcases vC (min q.2.1.1 q.2.2.1-(1-q.1.1.1)) 0 with l|h0|p
 · exact(h.continuousAt (x:=q)).congr
    ((b.continuousAt.eventually (je l)).mono
     fun r (y:min r.2.1.1 r.2.2.1-(1-r.1.1.1)<0)=>by
      dsimp[vr];rw[qO (by linarith)])
 · have n:=kE w (sub_eq_zero.mp h0)
   rw[ContinuousAt,q7];intro v i;have t:vr d q.1.1 q.2.1 q.2.2=min q.2.1.1 q.2.2.1:=by
    dsimp[vr];rw[qO (by linarith)]
   have A:=(q7.mp (h.continuousAt (x:=q))) v i;have B:=(q7.mp (j.continuousAt (x:=q))) v i
   refine(A.and B).mono fun r ⟨u,o⟩=> ?_
   rw[t];dsimp only[vr];split_ifs
   · exact u
   · exact n▸o
 · exact(j.continuousAt (x:=q)).congr
    ((b.continuousAt.eventually (v1 p)).mono
     fun r (y:0<min r.2.1.1 r.2.2.1-(1-r.1.1.1))=>by
      dsimp[vr];rw[zL (by linarith)])
private noncomputable def zq (a : zY 0 1) (s : qI) : zY 0 1 where
  toFun p :=
    @ite _ (qA a i0 ∧ 0 < s.1) (qY _)
      ⟨vr a s p.1 p.2, Qf a s p.1 p.2⟩ (xi p)
  continuous_toFun := by
    by_cases h : qA a i0 ∧ 0 < s.1
    · refine (qi ((km h.1).comp
        (Continuous.prodMk_right (⟨s, h.2⟩ : {s : qI // 0 < s.1}))) _).congr fun p => (qO h).symm
    · exact xi.continuous.congr fun p => (zL h).symm
private theorem k7 : (∀ add mul : zY 0 1, (qw add i0, zq mul i0) = (qW, xi)) ∧
 (∀ add mul : zY 0 1, xd add mul i0 i1 → (qw add i1, zq mul i1) = (add, mul)) ∧
 (∀ s : qI, (qw qW s, zq xi s) = (qW, xi)) ∧ (∀ mul : zY 0 1, ∀ s : qI, dist (zq mul s) xi ≤ s.1) ∧
 (∀ E D : zY 0 1, qA E i0 → qA D i0 → ∀ s : qI, dist (zq E s) (zq D s) ≤ s.1 * dist E D) ∧
 (∀ add mul : zY 0 1, ∀ s : qI, xd add mul i0 i1 → xd (qw add s) (zq mul s) i0 i1) ∧
 (∀ add mul : zY 0 1, ∀ s : qI, xd add mul i0 i1 → qA add i1 → qA (qw add s) i1) ∧
 (∀ add mul : zY 0 1, ∀ s : qI, xd add mul i0 i1 → add (i1, i1) = i1 → qw add s (i1, i1) = i1) ∧
 (∀ add mul : zY 0 1, ∀ s : qI, xd add mul i0 i1 →
 qA add (add (i1, i1)) → qA (qw add s) (qw add s (i1, i1))) ∧ (∀ s : qI, zq xi s = xi) ∧
 zd (fun q : (zY 0 1 × zY 0 1) × qI => (qw q.1.1 q.2, zq q.1.2 q.2))
 ({p : zY 0 1 × zY 0 1 | xd p.1 p.2 i0 i1} ×ˢ Set.univ) := by
 have i : ∀mul:zY 0 1,qA mul i0 → ∀s:qI,0<s.1 → ∀x y:qI,
  (zq mul s (x,y)).1=vr mul s x y:=fun mul hz s hs x y=>by
  have h:qA mul i0∧0<s.1:=⟨hz,hs⟩;change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO h]
 have S : ∀mul:zY 0 1,zq mul i0=xi:=fun mul=>by
  ext p;dsimp[zq];rw[zL fun h=>lt_irrefl (0:qa) h.2]
 have aC : ∀mul:zY 0 1,qA mul i0→zq mul i1=mul:=fun mul hz=>by
  ext⟨x,y⟩;rw[i mul hz i1 vt x y];dsimp only[vr];have Z:i1.1=1:=rfl;rw[Z,xP];split_ifs with h
  · rcases min_choice x.1 y.1 with k|n
    · have aA:x=i0:=qb (qZ (k▸h) x.2.1);rw[aA,(hz y).1];exact qo y.2.1
    · have av:y=i0:=qb (qZ (n▸h) y.2.1);rw[av,(hz x).2];exact qh x.2.1
  · simp[zu]
 have V : ∀s:qI,zq xi s=xi:=fun s=>by
  rcases q3 s.2.1 with J|hs
  · rw[show s=i0 from qb J.symm,S]
  · ext⟨x,y⟩;rw[i xi xF s hs x y]
    dsimp[vr];split_ifs with h
    · rfl
    · have ag:=qH h
      have ax:(x.1-(1-s.1))/s.1∈qd (0:qa) 1:=⟨qV (by linarith [ql x.1 y.1]) hs.le,
       (zW hs).mpr (by linarith [x.2.2])⟩
      have an:(y.1-(1-s.1))/s.1∈qd (0:qa) 1:=⟨qV (by linarith [qR x.1 y.1]) hs.le,
       (zW hs).mpr (by linarith [y.2.2])⟩
      rw[qr ax,qr an];dsimp[xi];rcases qv x.1 y.1 with F|ay
      · rw[qo (zf (by linarith) hs.le),qo F,
         mul_div_cancel₀ _ hs.ne',xK]
      · rw[qh (zf (by linarith) hs.le),qh ay,
         mul_div_cancel₀ _ hs.ne',xK]
 have P : ∀mul s,dist (zq mul s) xi≤s.1:=fun mul s=>
  (zc s.2.1).mpr fun⟨x,y⟩=>by
   change |(zq mul s (x,y)).1-min x.1 y.1| ≤ s.1;by_cases h:qA mul i0∧0<s.1
   · rw[i mul h.1 s h.2 x y];dsimp only[vr];split_ifs with aB
     · rw[xP,x5];exact s.2.1
     · have ag:=qH aB
       have aE:1-s.1≤min x.1 y.1∧min x.1 y.1≤1:=⟨ag.le,qu x.2.2⟩
       have hv:=(mul (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2
       rw[jq];constructor <;>
        linarith [zk s.2.1 hv.1,zr s.2.1 hv.2]
   · have hv:(zq mul s (x,y)).1=min x.1 y.1:=by
      change (@ite _ _ (qY _) _ _:qI).1=_;rw[zL h];rfl
     rw[hv,xP,x5];exact s.2.1
 have X : ∀E D,qA E i0→qA D i0 → ∀s:qI,dist (zq E s) (zq D s)≤s.1*dist E D:=fun E D ab a5 s=>
  (zc (zk s.2.1 xB)).mpr fun⟨x,y⟩=>by
   rcases q3 s.2.1 with J|hs
   · rw[show s=i0 from qb J.symm,S,S,dist_self];exact zk i0.2.1 xB
   · change |(zq E s (x,y)).1-(zq D s (x,y)).1| ≤ s.1*dist E D
     rw[i E ab s hs x y,i D a5 s hs x y];dsimp[vr];split_ifs
     · rw[xP,x5];exact zk s.2.1 xB
     · have az : ∀a b:qa,(1-s.1+s.1*a)-(1-s.1+s.1*b)=s.1*(a-b):=
        fun a b=>by ring
       rw[az,abs_mul,jl hs];exact zZ (qT (f:=E) (g:=D) _) hs.le
 have l : ∀mul:zY 0 1,qA mul i0 → ∀s:qI,0<s.1 → ∀x y:qI,1-s.1≤x.1→1-s.1≤y.1 →
  (zq mul s (x,y)).1=(1-s.1)+s.1 *(mul (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).1 ∧
  1-s.1≤(zq mul s (x,y)).1:=fun mul hz s hs x y k n=>by
  rw[i mul hz s hs x y];refine⟨?_,?_⟩
  · dsimp[vr];split_ifs with h
    · exact(kE hz (qZ h (ze k n))).symm
    · rfl
  · dsimp[vr];split_ifs
    · exact ze k n
    · linarith [zk hs.le (mul (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2.1]
 have K : ∀add:zY 0 1,qK add i0 → ∀s:qI,0<s.1 → ∀x y:qI,1-s.1≤x.1→1-s.1≤y.1 →
  (qw add s (x,y)).1=(1-s.1)+s.1 *(add (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).1 ∧
  1-s.1≤(qw add s (x,y)).1:=fun add ha s hs x y k n=>by
  have hh:(∀z,add (i0,z)=z∧add (z,i0)=z)∧0<s.1:=⟨ha.2,hs⟩
  have hv:(qw add s (x,y)).1=zx add s x y:=by
   change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO hh]
  rw[hv];refine⟨?_,?_⟩
  · dsimp[zx];split_ifs with h
    · exact(jI ha.2 hs (qZ h (ze k n))).symm
    · rfl
  · dsimp[zx];split_ifs
    · exact k.trans (qp _ _)
    · linarith [zk hs.le (add (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2.1]
 have o : ∀add:zY 0 1,qK add i0 → ∀s:qI,0<s.1 → ∀x y:qI,
  min x.1 y.1≤1-s.1→(qw add s (x,y)).1=max x.1 y.1:=fun add ha s hs x y h=>by
  have hh:(∀z,add (i0,z)=z∧add (z,i0)=z)∧0<s.1:=⟨ha.2,hs⟩
  have hv:(qw add s (x,y)).1=zx add s x y:=by
   change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO hh]
  rw[hv];dsimp[zx];rw[qO h]
 have r : ∀mul:zY 0 1,qA mul i0 → ∀s:qI,0<s.1 → ∀x y:qI,
  min x.1 y.1≤1-s.1→(zq mul s (x,y)).1=min x.1 y.1:=fun mul hz s hs x y h=>by
  rw[i mul hz s hs x y];dsimp[vr];rw[qO h]
 have N:xd qW xi i0 i1:=⟨⟨xx,vJ,jg,fun x y w=>qb (min_max_distrib_left x.1 y.1 w.1),
  fun x y w=>qb (min_max_distrib_right x.1 y.1 w.1)⟩,xF⟩
 have aa : ∀add mul s,xd add mul i0 i1 →
  xd (qw add s) (zq mul s) i0 i1:=fun add mul s h=>by
  rcases q3 s.2.1 with J|hs
  · rw[show s=i0 from qb J.symm,xh.1,S];exact N
  · have am:zD mul:=(vp vt h).2
    obtain⟨⟨ha,hac,hm,hld,_⟩,hmz⟩:=h;let A:=qw add s;let M:=zq mul s
    have W:zD M:=fun x y=>qb (by
     rw[i mul hmz s hs x y,i mul hmz s hs y x]
     dsimp[vr];rw[jv y.1 x.1,am])
    have aw : ∀x:qI,M (i1,x)=x∧M (x,i1)=x:=fun x=>by
     have hL:M (i1,x)=x:=qb (by
      rcases qv x.1 (1-s.1) with k|k
      · rw[r mul hmz s hs i1 x (qX k)];exact qh x.2.2
      · rw[(l mul hmz s hs i1 x (by dsimp[i1];linarith [s.2.1]) k).1]
        have a8:qg (((i1:qa)-(1-s.1))/s.1)=i1:=qb (by
         dsimp[i1];rw[ke,kH hs.ne',qr ⟨qx,qE 1⟩])
        have hq:(x.1-(1-s.1))/s.1∈qd (0:qa) 1:=
         ⟨qV (by linarith) hs.le,(zW hs).mpr (by linarith [x.2.2])⟩
        rw[a8,(hm.2 _).1,qr hq];dsimp
        rw[mul_div_cancel₀ _ hs.ne',xK])
     exact⟨hL,(W x i1).trans hL⟩
    have au:qA M i0:=fun x=>by
     have hL:M (i0,x)=i0:=qb (by
      rw[r mul hmz s hs i0 x (qu (zo.mpr s.2.2))]
      exact qo x.2.1)
     exact⟨hL,(W x i0).trans hL⟩
    have ap : ∀x y w:qI,M (M (x,y),w)=M (x,M (y,w)):=fun x y w=>qb (by
     by_cases a4:1-s.1≤x.1∧1-s.1≤y.1∧1-s.1≤w.1
     · obtain⟨k,n,B⟩:=a4
       have a1:=l mul hmz s hs x y k n;have ak:=l mul hmz s hs y w n B
       rw[(l mul hmz s hs _ w a1.2 B).1,(l mul hmz s hs x _ k ak.2).1]
       have al:qg (((M (x,y)).1-(1-s.1))/s.1) =
        mul (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1)):=by
        change qg (((zq mul s (x,y)).1-(1-s.1))/s.1)=_;rw[a1.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
       have ae:qg (((M (y,w)).1-(1-s.1))/s.1) =
        mul (qg ((y.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
        change qg (((zq mul s (y,w)).1-(1-s.1))/s.1)=_;rw[ak.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
       rw[al,ae,hm.1]
     · have c : ∀u v:qI,u.1≤1-s.1∨v.1≤1-s.1 →(M (u,v)).1=min u.1 v.1:=fun u v ao=>
        r mul hmz s hs u v (ao.elim qu qX)
       rcases qv x.1 (1-s.1) with k|k
       · rw[c _ w (zA (by rw[c x y (zA k)];exact(ql _ _).trans k)),
          c x y (zA k),c x _ (zA k)]
         rcases qv y.1 (1-s.1) with n|n
         · rw[c y w (zA n),xq]
         · rcases qv w.1 (1-s.1) with B|B
           · rw[c y w (z1 B),xq]
           · rw[qo (k.trans n),qo (k.trans B),qo (k.trans (l mul hmz s hs y w n B).2)]
       · rcases qv y.1 (1-s.1) with n|n
         · have F:M (x,y)=y:=qb ((c x y (z1 n)).trans (qh (n.trans k)))
           have a9:=c y w (zA n)
           rw[F,a9,c x _ (z1 (a9.trans_le ((ql _ _).trans n))),
            a9,qh ((ql _ _).trans (n.trans k))]
         · have B:w.1≤1-s.1:=q9 fun h'=>a4 ⟨k,n,h'.le⟩
           have a1:=(l mul hmz s hs x y k n).2
           rw[c _ w (z1 B),qh (B.trans a1),
            c x _ (z1 (by rw[c y w (z1 B)];exact(qR _ _).trans B)),
            c y w (z1 B),qh (B.trans n),qh (B.trans k)])
    have af : ∀x y w:qI,M (x,A (y,w))=A (M (x,y),M (x,w)):=fun x y w=>qb (by
     rcases qv x.1 (1-s.1) with k|k
     · have a7 : ∀t:qI,(M (x,t)).1=min x.1 t.1:=fun t=>r mul hmz s hs x t (qu k)
       have h1:=a7 (A (y,w));have h2:=a7 y;have h3:=a7 w
       rw[h1,o add ha s hs _ _ (qu (h2.trans_le ((ql _ _).trans k))),h2,h3]
       rcases qv y.1 (1-s.1) with n|n<;>rcases qv w.1 (1-s.1) with B|B
       · rw[o add ha s hs y w (qu n),min_max_distrib_left]
       · rw[o add ha s hs y w (qu n),qf (n.trans B),qo (k.trans B),qf (ql _ _)]
       · rw[o add ha s hs y w (qX B),qm (B.trans n),qo (k.trans n),qm (ql _ _)]
       · rw[qo (k.trans (K add ha s hs y w n B).2),qo (k.trans n),qo (k.trans B),vQ]
     · rcases qv y.1 (1-s.1) with n|n<;>rcases qv w.1 (1-s.1) with B|B
       · have G:(A (y,w)).1=max y.1 w.1:=o add ha s hs y w (qu n)
         have ai:(A (y,w)).1≤1-s.1:=G▸q4 n B
         have F:(M (x,y)).1=y.1:=(r mul hmz s hs x y (qX n)).trans (qh (n.trans k))
         have O:(M (x,w)).1=w.1:=(r mul hmz s hs x w (qX B)).trans (qh (B.trans k))
         rw[r mul hmz s hs x _ (qX ai),qh (ai.trans k),G,o add ha s hs _ _ (qu (F▸n)),F,O]
       · have G:A (y,w)=w:=qb
          ((o add ha s hs y w (qu n)).trans (qf (n.trans B)))
         have F:(M (x,y)).1=y.1:=(r mul hmz s hs x y (qX n)).trans (qh (n.trans k))
         have O:=(l mul hmz s hs x w k B).2;rw[G,o add ha s hs _ _ (qu (F▸n)),F,qf (n.trans O)]
       · have G:A (y,w)=y:=qb
          ((o add ha s hs y w (qX B)).trans (qm (B.trans n)))
         have O:(M (x,w)).1=w.1:=(r mul hmz s hs x w (qX B)).trans (qh (B.trans k))
         have F:=(l mul hmz s hs x y k n).2;rw[G,o add ha s hs _ _ (qX (O▸B)),O,qm (B.trans F)]
       · have G:=K add ha s hs y w n B
         have F:=l mul hmz s hs x y k n;have O:=l mul hmz s hs x w k B
         rw[(l mul hmz s hs x _ k G.2).1,(K add ha s hs _ _ F.2 O.2).1]
         have h1:qg (((A (y,w)).1-(1-s.1))/s.1) =
          add (qg ((y.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
          change qg (((qw add s (y,w)).1-(1-s.1))/s.1)=_;rw[G.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         have h2:qg (((M (x,y)).1-(1-s.1))/s.1) =
          mul (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1)):=by
          change qg (((zq mul s (x,y)).1-(1-s.1))/s.1)=_;rw[F.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         have h3:qg (((M (x,w)).1-(1-s.1))/s.1) =
          mul (qg ((x.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
          change qg (((zq mul s (x,w)).1-(1-s.1))/s.1)=_;rw[O.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         rw[h1,h2,h3,hld])
    have aD : ∀x y w:qI,M (A (x,y),w)=A (M (x,w),M (y,w)):=fun x y w=>by
     rw[W _ w,af,W w x,W w y]
    exact⟨⟨xh.2.2.2.2.2.1 add s ha,xh.2.2.2.2.2.2.1 add s ha hac,⟨ap,aw⟩,af,aD⟩,au⟩
 have Z : ∀add:zY 0 1,qK add i0 → ∀s:qI,0<s.1 →
  (qw add s (i1,i1)).1=1-s.1+s.1*(add (i1,i1)).1:=fun add ha s hs=>by
  have h1:1-s.1≤(i1:qa):=by dsimp[i1];linarith [s.2.1]
  have a8:qg (((i1:qa)-(1-s.1))/s.1)=i1:=qb (by
   dsimp[i1];rw[ke,kH hs.ne',qr ⟨qx,qE 1⟩])
  rw[(K add ha s hs i1 i1 h1 h1).1,a8]
 have R : ∀add mul s,xd add mul i0 i1 →
  add (i1,i1)=i1→qw add s (i1,i1)=i1:=fun add _ s h he=>by
  rcases q3 s.2.1 with J|hs
  · rw[show s=i0 from qb J.symm,xh.1];exact(xa i1).1
  · apply qb;rw[Z add h.1.1 s hs,he];change 1-s.1+s.1*1=1;ring
 have T : ∀add mul s,xd add mul i0 i1 →qA add (add (i1,i1))→qA (qw add s) (qw add s (i1,i1)):=
  fun add _ s h hze x=>by
   rcases q3 s.2.1 with J|hs
   · rw[show s=i0 from qb J.symm,xh.1]
     have:qW (i1,i1)=i1:=(xa i1).1;rw[this];exact xa x
   · let e':=qw add s (i1,i1)
     have L:e'.1=1-s.1+s.1*(add (i1,i1)).1:=Z add h.1.1 s hs;have Q:1-s.1≤e'.1:=by
      rw[L];linarith [zk hs.le (add (i1,i1)).2.1]
     have hL:qw add s (e',x)=e':=qb (by
      rcases qv x.1 (1-s.1) with k|k
      · rw[o add h.1.1 s hs e' x (qX k)];exact qm (k.trans Q)
      · rw[(K add h.1.1 s hs e' x Q k).1]
        have ar:qg ((e'.1-(1-s.1))/s.1)=add (i1,i1):=by
         rw[L,zG,mul_div_cancel_left₀ _ hs.ne',zu]
        rw[ar,(hze _).1,L])
     have hc:=xh.2.2.2.2.2.2.1 add s h.1.1 h.1.2.1;exact⟨hL,(hc x e').trans hL⟩
 have a2:zd (fun p:zY 0 1×qI=>zq p.1 p.2)
  ({m:zY 0 1|qA m i0}×ˢSet.univ):=by
  rintro⟨d,j⟩ ⟨I,_⟩;rw[ContinuousWithinAt,vB];intro ε a6;rcases q3 j.2.1 with J|H
  · rw[show j=i0 from qb J.symm,S]
    refine⟨ε,a6,fun⟨m,s⟩ _ hd=>(P m s).trans_lt ?_⟩
    have : |s.1-0| < ε:=(zT _ _).trans_lt hd;rwa[sub_zero,zi s.2.1] at this
  · let Spos:={s:qI // 0<s.1}
    let cur:=ContinuousMap.curry (⟨_,km I⟩:C(Spos×(qI×qI),qa))
    obtain⟨U,a3,ad⟩:=vR.mp (cur.continuous.continuousAt (x:=⟨j,H⟩)) (ε/2) (x4 a6)
    let δ:=min (ε/2) (min (j.1/2) U);refine⟨δ,vA (x4 a6) (vA (x4 H) a3),fun⟨m,s⟩ ⟨hz,_⟩ hd=> ?_⟩
    have aq:dist m d < ε/2:=((qp _ _).trans_lt hd).trans_le (ql _ _)
    have ah : |s.1-j.1| < j.1/2:=((zT _ _).trans_lt hd).trans_le ((qR _ _).trans (ql _ _))
    have ac : |s.1-j.1| < U:=((zT _ _).trans_lt hd).trans_le ((qR _ _).trans (qR _ _))
    have Y:0<s.1:=by linarith [(jr.mp ah).1]
    have h1:dist (zq m s) (zq d s) < ε/2:=(X m d hz I s).trans_lt ((zE xB s.2.2).trans_lt aq)
    have h2:dist (zq d s) (zq d j) < ε/2:=by
     have hc:=ad (x:=⟨s,Y⟩) ac
     have aj:dist (zq d s) (zq d j) =dist (cur ⟨s,Y⟩) (cur ⟨j,H⟩):=qZ ((zc xB).mpr fun p=>by
      change |(zq d s p).1-(zq d j p).1| ≤ _;rw[i d I s Y p.1 p.2,i d I j H p.1 p.2]
      exact qT (f:=cur ⟨s,Y⟩) (g:=cur ⟨j,H⟩) p)
      ((zc xB).mpr fun p=>by
       change |vr d s p.1 p.2-vr d j p.1 p.2| ≤ _;rw[←i d I s Y p.1 p.2,←i d I j H p.1 p.2]
       exact qT (f:=zq d s) (g:=zq d j) p)
     rwa[aj]
    linarith [dist_triangle (zq m s) (zq d s) (zq d j)]
 have a0:zd (fun q:(zY 0 1×zY 0 1)×qI=> (qw q.1.1 q.2,zq q.1.2 q.2))
  ({p:zY 0 1×zY 0 1|xd p.1 p.2 i0 i1}×ˢSet.univ):=
  (xh.2.2.2.2.2.2.2.2.2.comp ((qD.comp qD).prodMk qz).continuousOn
   (fun q hq=>⟨hq.1.1.1,trivial⟩)).prodMk
  (a2.comp ((qz.comp qD).prodMk qz).continuousOn (fun q hq=>⟨hq.1.2,trivial⟩))
 exact⟨fun a m=>vP (xh.1 a) (S m),fun a m h=>vP (xh.2.1 a h.1.1) (aC m h.2),
  fun s=>vP (xh.2.2.1 s) (V s),
  P,X,aa,
  fun a _ s h hz=>xh.2.2.2.2.2.2.2.1 a s h.1.1 hz,
  R,T,V,a0⟩
private theorem Qe (b a : zY 0 1) (s : qI) (h : x7 b a i0 i0) : x7 (qw b s) (qw a s) i0 i0 := by
 have B:=jx h;obtain⟨f,M,j,E,F⟩:=h;rcases q3 s.2.1 with I|hs
 · rw[show s=i0 from qb I.symm,xh.1,xh.1]
   exact⟨xx,vJ,xx,
    fun x y w=>qb (by change max x.1 (max y.1 w.1)=max (max x.1 y.1) (max x.1 w.1);rw[xs,←xs y.1
                       x.1,kc y.1 x.1,xs x.1 y.1,←xs x.1 x.1,vQ]),
    fun x y w=>qb (by change max (max x.1 y.1) w.1=max (max x.1 w.1) (max y.1 w.1);rw[xs x.1 w.1,←xs
                       w.1 y.1,kc w.1 y.1,xs y.1 w.1,vQ,xs])⟩
 · have d : ∀op:zY 0 1,qK op i0 → ∀x y:qI,1-s.1≤x.1→1-s.1≤y.1 →(qw op s (x,y)).1=(1-s.1)+s.1 *
    (op (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).1 ∧
    1-s.1≤(qw op s (x,y)).1:=fun op v x y hx hy=>by
    have K:(∀z,op (i0,z)=z∧op (z,i0)=z)∧0<s.1:=⟨v.2,hs⟩;have H:(qw op s (x,y)).1=zx op s x y:=by
     change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO K]
    rw[H];refine⟨?_,?_⟩
    · dsimp[zx];split_ifs with L
      · exact(jI v.2 hs (qZ L (ze hx hy))).symm
      · rfl
    · dsimp[zx];split_ifs
      · exact hx.trans (qp _ _)
      · linarith [zk hs.le (op (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1))).2.1]
   have c : ∀op:zY 0 1,qK op i0 → ∀x y:qI,
    min x.1 y.1≤1-s.1→(qw op s (x,y)).1=max x.1 y.1:=fun op v x y L=>by
    have K:(∀z,op (i0,z)=z∧op (z,i0)=z)∧0<s.1:=⟨v.2,hs⟩;have H:(qw op s (x,y)).1=zx op s x y:=by
     change (@ite _ _ (qY _) _ _:qI).1=_;rw[qO K]
    rw[H];dsimp[zx];rw[qO L]
   have p:=xh.2.2.2.2.2.2.2.2.1 b s f B
   have u : ∀x w:qI,1-s.1≤x.1→1-s.1≤w.1 →
    qw b s (x,qw a s (x,w))=qw a s (x,w):=fun x w hx hw=>by
    apply qb
    have g:=d a j x w hx hw;rw[(d b f x _ hx g.2).1]
    have J:qg (((qw a s (x,w)).1-(1-s.1))/s.1) =
     a (qg ((x.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
     rw[g.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
    rw[J]
    set ux:=qg ((x.1-(1-s.1))/s.1)
    set uw:=qg ((w.1-(1-s.1))/s.1)
    have C:b (ux,a (ux,uw))=a (ux,uw):=by
     calc b (ux,a (ux,uw))=b (a (ux,i0),a (ux,uw)):=by rw[(j.2 ux).2]
       _=a (ux,b (i0,uw)):=(E ux i0 uw).symm
       _=a (ux,uw):=by rw[(f.2 uw).1]
    rw[C,g.1]
   have q : ∀x w:qI,1-s.1≤x.1→1-s.1≤w.1 →
    qw b s (w,qw a s (x,w))=qw a s (x,w):=fun x w hx hw=>by
    apply qb
    have g:=d a j x w hx hw;rw[(d b f w _ hw g.2).1]
    have J:qg (((qw a s (x,w)).1-(1-s.1))/s.1) =
     a (qg ((x.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
     rw[g.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
    rw[J]
    set ux:=qg ((x.1-(1-s.1))/s.1)
    set uw:=qg ((w.1-(1-s.1))/s.1)
    have C:b (uw,a (ux,uw))=a (ux,uw):=by
     calc b (uw,a (ux,uw))=b (a (i0,uw),a (ux,uw)):=by rw[(j.2 uw).1]
       _=a (b (i0,ux),uw):=(F i0 ux uw).symm
       _=a (ux,uw):=by rw[(f.2 ux).1]
    rw[C,g.1]
   have A:=xh.2.2.2.2.2.2.1 b s f M
   refine⟨xh.2.2.2.2.2.1 b s f,A,xh.2.2.2.2.2.1 a s j,fun x y w=> ?_,fun x y w=> ?_⟩
   · rcases qv x.1 (1-s.1) with hx|hx
     · have l : ∀t:qI,(qw a s (x,t)).1=max x.1 t.1:=fun t=>c a j x t (qu hx)
       apply qb;rw[l];rcases qv y.1 (1-s.1) with hy|hy<;>rcases qv w.1 (1-s.1) with hw|hw
       · have i:(qw a s (x,y)).1≤1-s.1:=(l y).trans_le (q4 hx hy)
         rw[c b f y w (qu hy),c b f _ _ (qu i),
          l,l];symm;rw[xs,←xs y.1 x.1,kc y.1 x.1,xs x.1 y.1,←xs x.1 x.1,vQ]
       · have i:(qw a s (x,y)).1≤1-s.1:=(l y).trans_le (q4 hx hy)
         have m:qw a s (x,w)=w:=qb ((l w).trans (qf (hx.trans hw)))
         rw[c b f y w (qu hy),qf (hy.trans hw),qf (hx.trans hw),m,c b f _ w (qu i),qf (i.trans hw)]
       · have m:(qw a s (x,w)).1≤1-s.1:=(l w).trans_le (q4 hx hw)
         have i:qw a s (x,y)=y:=qb ((l y).trans (qf (hx.trans hy)))
         rw[c b f y w (qX hw),qm (hw.trans hy),qf (hx.trans hy),i,c b f y _ (qX m),qm (m.trans hy)]
       · have i:qw a s (x,y)=y:=qb ((l y).trans (qf (hx.trans hy)))
         have m:qw a s (x,w)=w:=qb ((l w).trans (qf (hx.trans hw)))
         rw[qf (hx.trans (d b f y w hy hw).2),i,m]
     · rcases qv y.1 (1-s.1) with hy|hy<;>rcases qv w.1 (1-s.1) with hw|hw
       · have r:(qw b s (y,w)).1≤1-s.1:=(c b f y w (qu hy)).trans_le (q4 hy hw)
         have i:qw a s (x,y)=x:=qb ((c a j x y (qX hy)).trans (qm (hy.trans hx)))
         have m:qw a s (x,w)=x:=qb ((c a j x w (qX hw)).trans (qm (hw.trans hx)));rw[i,m,p x]
         exact qb ((c a j x _ (qX r)).trans (qm (r.trans hx)))
       · have o:qw b s (y,w)=w:=qb
          ((c b f y w (qu hy)).trans (qf (hy.trans hw)))
         have i:qw a s (x,y)=x:=qb ((c a j x y (qX hy)).trans (qm (hy.trans hx)))
         rw[o,i,u x w hx hw]
       · have o:qw b s (y,w)=y:=qb
          ((c b f y w (qX hw)).trans (qm (hw.trans hy)))
         have m:qw a s (x,w)=x:=qb ((c a j x w (qX hw)).trans (qm (hw.trans hx)))
         rw[o,m,A _ x,u x y hx hy]
       · apply qb
         have o:=d b f y w hy hw;have D:=d a j x y hx hy;have g:=d a j x w hx hw
         rw[(d a j x _ hx o.2).1,(d b f _ _ D.2 g.2).1]
         have c1:qg (((qw b s (y,w)).1-(1-s.1))/s.1) =
          b (qg ((y.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
          rw[o.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         have c2:qg (((qw a s (x,y)).1-(1-s.1))/s.1) =
          a (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1)):=by
          rw[D.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         have c3:qg (((qw a s (x,w)).1-(1-s.1))/s.1) =
          a (qg ((x.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
          rw[g.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         rw[c1,c2,c3,E]
   · rcases qv w.1 (1-s.1) with hw|hw
     · have k : ∀t:qI,(qw a s (t,w)).1=max t.1 w.1:=fun t=>c a j t w (qX hw)
       apply qb;rw[k];rcases qv x.1 (1-s.1) with hx|hx<;>rcases qv y.1 (1-s.1) with hy|hy
       · have i:(qw a s (x,w)).1≤1-s.1:=(k x).trans_le (q4 hx hw)
         rw[c b f x y (qu hx),c b f _ _ (qu i),
          k,k];rw[xs x.1 w.1,←xs w.1 y.1,kc w.1 y.1,xs y.1 w.1,vQ,xs]
       · have i:(qw a s (x,w)).1≤1-s.1:=(k x).trans_le (q4 hx hw)
         have m:qw a s (y,w)=y:=qb ((k y).trans (qm (hw.trans hy)))
         rw[c b f x y (qu hx),qf (hx.trans hy),qm (hw.trans hy),m,c b f _ y (qu i),qf (i.trans hy)]
       · have m:(qw a s (y,w)).1≤1-s.1:=(k y).trans_le (q4 hy hw)
         have i:qw a s (x,w)=x:=qb ((k x).trans (qm (hw.trans hx)))
         rw[c b f x y (qX hy),qm (hy.trans hx),qm (hw.trans hx),i,c b f x _ (qX m),qm (m.trans hx)]
       · have i:qw a s (x,w)=x:=qb ((k x).trans (qm (hw.trans hx)))
         have m:qw a s (y,w)=y:=qb ((k y).trans (qm (hw.trans hy)))
         rw[qm (hw.trans (d b f x y hx hy).2),i,m]
     · rcases qv x.1 (1-s.1) with hx|hx<;>rcases qv y.1 (1-s.1) with hy|hy
       · have r:(qw b s (x,y)).1≤1-s.1:=(c b f x y (qu hx)).trans_le (q4 hx hy)
         have i:qw a s (x,w)=w:=qb ((c a j x w (qu hx)).trans (qf (hx.trans hw)))
         have m:qw a s (y,w)=w:=qb ((c a j y w (qu hy)).trans (qf (hy.trans hw)));rw[i,m,p w]
         exact qb ((c a j _ w (qu r)).trans (qf (r.trans hw)))
       · have n:qw b s (x,y)=y:=qb
          ((c b f x y (qu hx)).trans (qf (hx.trans hy)))
         have i:qw a s (x,w)=w:=qb ((c a j x w (qu hx)).trans (qf (hx.trans hw)))
         rw[n,i,q y w hy hw]
       · have n:qw b s (x,y)=x:=qb
          ((c b f x y (qX hy)).trans (qm (hy.trans hx)))
         have m:qw a s (y,w)=w:=qb ((c a j y w (qu hy)).trans (qf (hy.trans hw)))
         rw[n,m,A _ w,q x w hx hw]
       · apply qb
         have n:=d b f x y hx hy;have g:=d a j x w hx hw;have G:=d a j y w hy hw
         rw[(d a j _ w n.2 hw).1,(d b f _ _ g.2 G.2).1]
         have c1:qg (((qw b s (x,y)).1-(1-s.1))/s.1) =
          b (qg ((x.1-(1-s.1))/s.1),qg ((y.1-(1-s.1))/s.1)):=by
          rw[n.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         have c2:qg (((qw a s (x,w)).1-(1-s.1))/s.1) =
          a (qg ((x.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
          rw[g.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         have c3:qg (((qw a s (y,w)).1-(1-s.1))/s.1) =
          a (qg ((y.1-(1-s.1))/s.1),qg ((w.1-(1-s.1))/s.1)):=by
          rw[G.1,zG,mul_div_cancel_left₀ _ hs.ne',zu]
         rw[c1,c2,c3,F]
private theorem kW :
    ∃ b a : zY 0 1, qK b i0 ∧ zD b ∧ qA b i1 ∧
      qK a i0 ∧ zD a ∧ qA a i1 ∧
      let mid : zY 0 1 :=
        { toFun := fun p => ⟨((b p).1 + (a p).1) / 2,
            by linarith [(b p).2.1, (a p).2.1], by linarith [(b p).2.2, (a p).2.2]⟩
          continuous_toFun := qi
            (((qc.comp b.continuous).add
              (qc.comp a.continuous)).div_const 2) _ }
      ¬ ∃ u : qI, qK mid u := by
  refine ⟨qW, xv, xx, vJ, xa,
    ji, Qg, v7, ?_⟩
  intro mid ⟨u, hmid⟩
  let x : qI := ⟨1 / 3, by norm_num, by norm_num⟩
  let y : qI := ⟨2 / 3, by norm_num, by norm_num⟩
  have h := qq qn (hmid.1 x x y)
  have c : (max x.1 x.1 + min 1 (x.1 + x.1)) / 2 = (1 / 2 : qa) := by dsimp [x]; norm_num
  have d : (max x.1 y.1 + min 1 (x.1 + y.1)) / 2 = (5 / 6 : qa) := by dsimp [x, y]; norm_num
  change (max ((max x.1 x.1 + min 1 (x.1 + x.1)) / 2) y.1 +
          min 1 ((max x.1 x.1 + min 1 (x.1 + x.1)) / 2 + y.1)) / 2 =
         (max x.1 ((max x.1 y.1 + min 1 (x.1 + y.1)) / 2) +
          min 1 (x.1 + (max x.1 y.1 + min 1 (x.1 + y.1)) / 2)) / 2 at h
  rw [c, d] at h; dsimp [x, y] at h; norm_num at h
private def vw (t : ℕ → qI) : Set qa :=
 {1} ∪ ⋃ k : ℕ,qd (1-1/(2:qa)^k) (1-1/(2:qa)^k+(t k).1/(2:qa)^(k+2))
private theorem xX (t : ℕ → qI) : vw t ⊆ qd (0 : qa) 1 ∧ zI (vw t) ∧
 (0 : qa) ∈ vw t ∧ (1 : qa) ∈ vw t := by
 let a (k : ℕ):qa:=1-1/(2:qa)^k;let c (k : ℕ):qa:=a k+(t k).1/(2:qa)^(k+2)
 have g : ∀k : ℕ,0≤a k∧a k≤c k∧c k<a (k+1)∧a (k+1)<1:=fun k=>by
  have m:(0:qa)<2^k:=by positivity
  have d:1≤(2:qa)^k:=one_le_pow₀ (by norm_num);have s:a (k+1)-a k=2/(2:qa)^(k+2):=by
   dsimp[a];rw[pow_succ,pow_succ,pow_succ];field_simp;ring
  have p:c k-a k≤1/(2:qa)^(k+2):=by
   dsimp[c];rw[zG];exact zf (t k).2.2 (by positivity)
  refine⟨zo.mpr (div_le_one_of_le₀ d m.le),kl (qV (t k).2.1 (by positivity)),
   by have v:(0:qa)<1/(2:qa)^(k+2):=by positivity
      have:(1:qa)/2^(k+2)<2/2^(k+2):=by
       rw[show (2:qa)/2^(k+2)=1/2^(k+2)+1/2^(k+2) by ring];linarith
      linarith,
   by dsimp[a];linarith [show (0:qa)<1/(2:qa)^(k+1) by positivity]⟩
 refine⟨?_,?_,z1 (Set.mem_iUnion.mpr ⟨0,by norm_num,
  by dsimp[a];linarith [qV (t 0).2.1 (by norm_num:(0:qa)≤2^2)]⟩),
  zA rfl⟩
 · rintro r (rfl|hr)
   · exact⟨qx,qE 1⟩
   · obtain⟨k,i,b⟩:=Set.mem_iUnion.mp hr
     obtain⟨d,_,A,B⟩:=g k;exact⟨d.trans i,b.trans (A.trans B).le⟩
 · refine IsSeqClosed.isClosed fun u r hu hr=> ?_
   by_cases l:r=1
   · exact zA l
   · have w:r<1:=qy (le_of_tendsto hr (xt fun n=>by
      rcases hu n with d|h
      · rw[d]
      · obtain⟨k,_,b⟩:=Set.mem_iUnion.mp h
        exact b.trans ((g k).2.2.1.trans (g k).2.2.2).le)) l
     let mid:=(r+1)/2;have f:Tendsto a q6 (nhds 1):=by
      have m:Tendsto (fun k : ℕ =>((1/2:qa))^k) q6 (nhds 0):=xz (by norm_num) (by norm_num)
      have d:Tendsto (fun k : ℕ =>(1:qa)-(1/2:qa)^k) q6 (nhds (1-0)):=z3.sub m;rw[sub_zero] at d
      exact d.congr fun k=>by dsimp[a];rw[one_div_pow]
     obtain⟨K,C⟩:=(f.eventually (v1 (by dsimp[mid];linarith:mid<1))).exists
     let F:Set qa:= ⋃ k∈Finset.range K,qd (a k) (c k)
     have j:zI F:=(Finset.range K).finite_toSet.isClosed_biUnion
      fun _ _=>isClosed_Icc
     have q : ∀ᶠ n in q6,u n∈F:=
      (hr.eventually (je (by dsimp[mid];linarith:r<mid))).mono fun n hn=>by
       rcases hu n with d|hm
       · rw[d] at hn;dsimp[mid] at hn;linarith
       · obtain⟨k,i,b⟩:=Set.mem_iUnion.mp hm
         refine Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (qH fun o=> ?_),i,b⟩
         have y:a K≤a k:=sub_le_sub_left
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) o)) 1
         linarith
     obtain⟨k,_,x⟩:=Set.mem_iUnion₂.mp (j.mem_of_tendsto hr q);exact z1 (Set.mem_iUnion.mpr ⟨k,x⟩)
private noncomputable def zS (t : ℕ → qI) : zY 0 1 :=
 ja (xX t).2.1 (xX t).2.2.1 (xX t).2.2.2 (fun _=>true)
private theorem vM : (∀ t : ℕ → qI, qK (zS t) i0 ∧ zD (zS t) ∧ qA (zS t) i1) ∧ (∀ b d : ℕ → qI,
 dist (zS b) (zS d) = ⨆ k : ℕ, |(b k).1 - (d k).1| / (2 : qa) ^ (k + 2)) ∧
 Topology.IsEmbedding zS := by
 let a (k : ℕ):qa:=1-1/(2:qa)^k;let c (t : ℕ → qI) (k : ℕ):qa:=a k+(t k).1/(2:qa)^(k+2)
 have C:zV a:=fun j k ab=> sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
  (pow_lt_pow_right₀ (by norm_num) ab)) 1
 have w : ∀t k,a k≤c t k∧c t k<a (k+1) ∧
  c t k-a k≤1/(2:qa)^(k+2)∧1/(2:qa)^(k+2)≤a (k+1)-c t k:=by
  intro t k;have ak:a (k+1)-a k=2/(2:qa)^(k+2):=by
   dsimp[a];rw[pow_succ,pow_succ,pow_succ];field_simp;ring
  have aq:0≤(t k).1/(2:qa)^(k+2):=qV (t k).2.1 (by positivity)
  have ap:(t k).1/(2:qa)^(k+2)≤1/(2:qa)^(k+2):=zf (t k).2.2 (by positivity)
  have N:(0:qa)<1/(2:qa)^(k+2):=by positivity
  have al:(2:qa)/2^(k+2)=1/2^(k+2)+1/2^(k+2):=by ring
  dsimp[c];exact⟨by linarith,by linarith,by linarith,by linarith⟩
 have a6 : ∀t k,∀r∈vF (c t k) (a (k+1)),r∉vw t:=by
  rintro t k r ⟨ao,am⟩ (rfl|hm)
  · have:a (k+1)<1:=by
     dsimp[a];linarith [show (0:qa)<1/(2:qa)^(k+1) by positivity]
    linarith
  · obtain⟨j,an,ar⟩:=Set.mem_iUnion.mp hm
    rcases vC j k with a4|rfl|G
    · have:c t j<a k:=(w t j).2.1.trans_le (C.monotone (by omega));linarith [(w t k).1]
    · linarith
    · have:a (k+1)≤a j:=C.monotone (by omega);linarith
 have Q : ∀t k,c t k∈vw t:=fun t k=> z1 (Set.mem_iUnion.mpr ⟨k,(w t k).1,qE _⟩)
 have R : ∀t k,a k∈vw t:=fun t k=> z1 (Set.mem_iUnion.mpr ⟨k,qE _,(w t k).1⟩)
 have i : ∀t k (x y:qI),x.1∈qd (a k) (a (k+1)) →y.1∈qd (a k) (a (k+1)) →
  (zS t (x,y)).1=max (max x.1 y.1) (min (a (k+1)) (x.1+y.1-c t k)):=by
  intro t k x y hx hy;have N:=xX t;change qQ (vw t) (fun _=>true) x.1 y.1=_
  by_cases H:min x.1 y.1≤c t k
  · have B:qQ (vw t) (fun _=>true) x.1 y.1=max x.1 y.1:=by
     rcases qv (c t k) (max x.1 y.1) with T|a4
     · dsimp[qQ];rw[qO ⟨c t k,Q t k,H,T⟩]
     · dsimp[qQ];rw[qO ⟨max x.1 y.1,z1 (Set.mem_iUnion.mpr
        ⟨k,hx.1.trans (qp _ _),a4⟩),min_le_max,qE _⟩]
    have h2:min (a (k+1)) (x.1+y.1-c t k)≤max x.1 y.1:=(qR _ _).trans (by
     rcases min_choice x.1 y.1 with h'|h'
     · linarith [h'▸H,zT x.1 y.1]
     · linarith [h'▸H,qp x.1 y.1])
    rw[B,qm h2]
  · have G:=qH H
    have s:x.1∈qd (c t k) (a (k+1)):=⟨((ql _ _).trans' G.le),hx.2⟩
    have I:y.1∈qd (c t k) (a (k+1)):=⟨((qR _ _).trans' G.le),hy.2⟩
    rw[zB N.2.1 N.2.2.1 N.2.2.2 _ (Q t k) (R t (k+1))
     (N.1 (Q t k)).1 (N.1 (R t (k+1))).2 (w t k).2.1 (a6 t k) s I]
    dsimp[z0]
    symm;apply qf
    exact q4 (ze hx.2 (by linarith [I.1])) (ze hy.2 (by linarith [s.1]))
 have o : ∀t,qK (zS t) i0∧zD (zS t) ∧
  qA (zS t) i1:=fun t=>by
  obtain⟨B,h2,h3,_,_⟩:=vv (xX t).1 (xX t).2.1 (xX t).2.2.1 (xX t).2.2.2 (fun _=>true);exact⟨B,h2,h3⟩
 have D : ∀b d : ℕ → qI,dist (zS b) (zS d) =
  ⨆ k : ℕ,|(b k).1-(d k).1| / (2:qa)^(k+2):=fun b d=>by
  have F:BddAbove (Set.range fun k : ℕ => |(b k).1-(d k).1| / (2:qa)^(k+2)):=⟨1,by
   rintro _ ⟨k,rfl⟩
   have B : |(b k).1-(d k).1| ≤ 1:=
    jq.mpr ⟨by linarith [(b k).2.1,(d k).2.2],by linarith [(b k).2.2,(d k).2.1]⟩
   have h2:(1:qa)≤(2:qa)^(k+2):=one_le_pow₀ (by norm_num)
   exact(zW (by positivity)).mpr (B.trans h2)⟩
  have l:0 ≤ ⨆ k : ℕ,|(b k).1-(d k).1| / (2:qa)^(k+2):=
   (qV (xU _) (by positivity)).trans (le_ciSup F 0)
  apply qZ
  · refine(zc l).mpr fun⟨x,y⟩=> ?_
    by_cases B:max x.1 y.1=1
    · rcases max_choice x.1 y.1 with hx|hy
      · have ag:x=i1:=qb (hx.symm.trans B);rw[ag,((o b).2.2 y).1,((o d).2.2 y).1,dist_self];exact l
      · have ad:y=i1:=qb (hy.symm.trans B);rw[ad,((o b).2.2 x).2,((o d).2.2 x).2,dist_self];exact l
    · have Z:max x.1 y.1<1:=qy (q4 x.2.2 y.2.2) B
      have P:min x.1 y.1<1:=min_le_max.trans_lt Z
      have a0 : ∃k : ℕ,a k≤min x.1 y.1∧min x.1 y.1<a (k+1):=by
       have Y:Tendsto a q6 (nhds 1):=by
        have N:Tendsto (fun k : ℕ =>((1/2:qa))^k) q6 (nhds 0):=xz (by norm_num) (by norm_num)
        have B:Tendsto (fun k : ℕ =>(1:qa)-(1/2:qa)^k) q6 (nhds (1-0)):=z3.sub N;rw[sub_zero] at B
        exact B.congr fun k=>by dsimp[a];rw[one_div_pow]
       have U : ∃m : ℕ,min x.1 y.1<a m:=(Y.eventually (v1 P)).exists;let m:=Nat.find U
       have M:min x.1 y.1<a m:=Nat.find_spec U;have a7:0<m:=Nat.pos_of_ne_zero fun aa=>by
        rw[aa] at M;have ac:a 0=0:=by dsimp[a];norm_num
        rw[ac] at M;linarith [ze x.2.1 y.2.1]
       refine⟨m-1,q9 (Nat.find_min U (by omega)),?_⟩
       have af:m-1+1=m:=by omega
       rwa[af]
      obtain⟨k,a2,a1⟩:=a0;by_cases E:max x.1 y.1≤a (k+1)
      · have s:x.1∈qd (a k) (a (k+1)):=⟨a2.trans (ql _ _),(qp _ _).trans E⟩
        have I:y.1∈qd (a k) (a (k+1)):=⟨a2.trans (qR _ _),(zT _ _).trans E⟩
        change |(zS b (x,y)).1-(zS d (x,y)).1| ≤ _;rw[i b k x y s I,i d k x y s I]
        have ah : ∀p q r:qa,|max p q-max p r| ≤ |q-r| := fun p q r=>by
         rw[jq];constructor <;>
          cases max_cases p q<;>cases max_cases p r <;>
          linarith [neg_abs_le (q-r),le_abs_self (q-r)]
        have ai : ∀p q r:qa,|min p q-min p r| ≤ |q-r| := fun p q r=>by
         rw[jq];constructor <;>
          cases min_cases p q<;>cases min_cases p r <;>
          linarith [neg_abs_le (q-r),le_abs_self (q-r)]
        have L : |(x.1+y.1-c b k)-(x.1+y.1-c d k)| =
         |(b k).1-(d k).1| / (2:qa)^(k+2):=by
         have:(x.1+y.1-c b k)-(x.1+y.1-c d k) =
          -((b k).1-(d k).1)/(2:qa)^(k+2):=by dsimp[c];ring
         rw[this,neg_div,abs_neg,abs_div,jl (by positivity:(0:qa)<(2:qa)^(k+2))]
        exact((ah _ _ _).trans ((ai _ _ _).trans L.le)).trans (le_ciSup F k)
      · have G:=qH E
        have ae:(zS b (x,y)).1 =qQ (vw b) (fun _=>true) x.1 y.1:=rfl
        have a9:(zS d (x,y)).1 =qQ (vw d) (fun _=>true) x.1 y.1:=rfl
        change |(zS b (x,y)).1-(zS d (x,y)).1| ≤ _;rw[ae,a9];dsimp[qQ]
        rw[qO ⟨a (k+1),R b (k+1),a1.le,G.le⟩,qO ⟨a (k+1),R d (k+1),a1.le,G.le⟩,xP,x5];exact l
  · refine ciSup_le fun k=> ?_
    have J : ∀u v : ℕ → qI,(u k).1≤(v k).1 →
     ((v k).1-(u k).1)/(2:qa)^(k+2)≤dist (zS u) (zS v):=by
     intro u v a5;have S:=(xX v).1 (Q v k);let x:qI:=⟨c v k,S⟩
     have s:x.1∈qd (a k) (a (k+1)):=⟨(w v k).1,(w v k).2.1.le⟩;have A:=qT (f:=zS u) (g:=zS v) (x,x)
     change |(zS u (x,x)).1-(zS v (x,x)).1| ≤ _ at A;rw[i u k x x s s,i v k x x s s] at A
     have L:c v k-c u k=((v k).1-(u k).1)/(2:qa)^(k+2):=by
      dsimp[c];ring
     have a8:c v k-c u k≤a (k+1)-c v k:=by
      have B:c v k-c u k≤1/(2:qa)^(k+2):=by
       rw[L];exact zf
        (by linarith [(u k).2.1,(v k).2.2]) (by positivity)
      exact B.trans (w v k).2.2.2
     have V:max (max x.1 x.1) (min (a (k+1)) (x.1+x.1-c v k))=c v k:=by
      dsimp[x];rw[vQ,show c v k+c v k-c v k=c v k by ring,
       qh (w v k).2.1.le,vQ]
     have W:max (max x.1 x.1) (min (a (k+1)) (x.1+x.1-c u k)) =
      2*c v k-c u k:=by
      dsimp[x];rw[vQ,show c v k+c v k-c u k=2*c v k-c u k by ring,
       qh (by linarith),qf (by
        have:0≤c v k-c u k:=by
         rw[L];exact qV (zo.mpr a5) (by positivity)
        linarith)]
     rw[W,V,show 2*c v k-c u k-c v k=c v k-c u k by ring,
      L,zi (qV (zo.mpr a5) (by positivity))] at A
     exact A
    rcases qv (b k).1 (d k).1 with h|h
    · rw[abs_sub_comm,zi (zo.mpr h)];exact J b d h
    · rw[zi (zo.mpr h),j2];exact J d b h
 have a3:Function.Injective zS:=fun b d h=>by
  funext k;apply qb
  have Y:dist (zS b) (zS d)=0:=by rw[h,dist_self]
  rw[D] at Y
  have F:BddAbove (Set.range fun j : ℕ => |(b j).1-(d j).1| / (2:qa)^(j+2)):=⟨1,by
   rintro _ ⟨j,rfl⟩
   exact(zW (by positivity)).mpr ((jq.mpr ⟨by linarith [(b j).2.1,(d j).2.2],
    by linarith [(b j).2.2,(d j).2.1]⟩).trans (one_le_pow₀ (by norm_num)))⟩
  have H : |(b k).1-(d k).1| / (2:qa)^(k+2)≤0:=(le_ciSup F k).trans Y.le
  have T:0 ≤ |(b k).1-(d k).1| / (2:qa)^(k+2):=qV (xU _) (by positivity)
  exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp (qZ H T)).resolve_right
   (by positivity)))
 have X:Continuous zS:=by
  rw[zF];intro n;rw[ContinuousAt,q7];intro ε O
  have Y:Tendsto (fun K : ℕ =>(1:qa)/(2:qa)^(K+2)) q6 (nhds 0):=by
   have N:Tendsto (fun K : ℕ =>((1/2:qa))^(K+2)) q6 (nhds 0):=(xD 2).mpr
    (xz (by norm_num) (by norm_num))
   exact N.congr fun K=>by rw[one_div_pow]
  obtain⟨K,hK⟩:=(Y.eventually (je (x4 O))).exists
  have aj : ∀ᶠ t : ℕ → qI in nhds n,∀k∈Finset.range K,|(t k).1-(n k).1| < ε/2:=by
   rw[Filter.eventually_all_finset];intro k _
   exact((continuous_apply k).continuousAt (x:=n)).eventually (Metric.ball_mem_nhds (n k) (x4 O))
  refine aj.mono fun t ht=> ?_
  rw[D];refine jE (ciSup_le fun k=> ?_) (kQ O)
  by_cases hk:k<K
  · have B:=(ht k (Finset.mem_range.mpr hk)).le
    exact(zf B (by positivity)).trans (div_le_self (x4 O).le (one_le_pow₀ (by norm_num)))
  · have B : |(t k).1-(n k).1| ≤ 1:=
     jq.mpr ⟨by linarith [(t k).2.1,(n k).2.2],by linarith [(t k).2.2,(n k).2.1]⟩
    exact(zf B (by positivity)).trans ((one_div_le_one_div_of_le (by positivity)
     (pow_le_pow_right₀ (by norm_num) (by omega:K+2≤k+2))).trans hK.le)
 exact⟨o,D,(X.isClosedEmbedding a3).isEmbedding⟩
private noncomputable def kF (a : qa) (u : qI) : qI :=
 ⟨u.1^a/(u.1^a+(1-u.1)^a),
  by
   have c:0≤u.1^a:=zK u.2.1 a;have b:0≤(1-u.1)^a:=zK (zo.mpr u.2.2) a;exact qV c (vy c b),
  by
   have c:0≤u.1^a:=zK u.2.1 a;have b:0≤(1-u.1)^a:=zK (zo.mpr u.2.2) a
   exact div_le_one_of_le₀ (kl b) (vy c b)⟩
private theorem jK (a : qa) (u : qI) : 0 < u.1 ^ a + (1 - u.1) ^ a := by
 have d:0≤u.1^a:=zK u.2.1 a;have c:0≤(1-u.1)^a:=zK (zo.mpr u.2.2) a
 rcases lt_or_eq_of_le u.2.1 with hu|hu
 · linarith [jd hu a]
 · have b:0<1-u.1:=by linarith
   linarith [jd b a]
private theorem k9 {a : qa} (d : 0 < a) : Continuous (kF a) := by
 have h : ∀g:qI→qa,Continuous g→(∀u,0 ≤ g u)→Continuous (fun u=>(g u)^a):=
  fun g hg b=>zF.mpr fun u=>by
   rcases q3 (b u) with h0|c
   · rw[ContinuousAt,←h0,Real.zero_rpow d.ne',q7];intro k f
     have l:0<k^(1/a):=jd f _;refine((q7.mp (hg.continuousAt (x:=u))) _ l).mono fun v i=> ?_
     rw[←h0,vj,sub_zero,zi (b v)] at i;rw[vj,sub_zero,zi (zK (b v) a)]
     calc (g v)^a<(k^(1/a))^a:=Real.rpow_lt_rpow (b v) i d
       _=k:=by rw[←kp f.le,one_div_mul_cancel d.ne',rpow_one]
   · have j:ContinuousAt (fun v:qI=>Real.exp (Real.log (g v)*a)) u:=
      Real.continuous_exp.continuousAt.comp
       (((continuousAt_log c.ne').comp hg.continuousAt).mul continuousAt_const)
     exact j.congr (((hg.continuousAt.eventually (v1 c))).mono
      fun v (i:0 < g v)=>(rpow_def_of_pos i a).symm)
 have m:Continuous (fun u:qI=>u.1^a):=h _ qc fun u=>u.2.1
 have n:Continuous (fun u:qI=>(1-u.1)^a):=h _ ((qe:Continuous fun _:qI=>(1:qa)).sub qc)
  fun u=>zo.mpr u.2.2
 exact qi (m.div (m.add n) fun u=>(jK a u).ne') _
private noncomputable def xM {a : qa} (b : 0 < a) : qI ≃ₜ qI where
  toFun := kF a
  invFun := kF (1 / a)
  left_inv u := qb (by
    dsimp only [kF]
    have hd := jK a u
    have f : 0 ≤ u.1 ^ a := zK u.2.1 a
    have d : 0 ≤ (1 - u.1) ^ a := zK (zo.mpr u.2.2) a
    have c : 1 - u.1 ^ a / (u.1 ^ a + (1 - u.1) ^ a) =
        (1 - u.1) ^ a / (u.1 ^ a + (1 - u.1) ^ a) := by field_simp; ring
    change (u.1 ^ a / (u.1 ^ a + (1 - u.1) ^ a)) ^ (1 / a) /
      ((u.1 ^ a / (u.1 ^ a + (1 - u.1) ^ a)) ^ (1 / a) +
       (1 - u.1 ^ a / (u.1 ^ a + (1 - u.1) ^ a)) ^ (1 / a)) = u.1
    rw [c, Real.div_rpow f hd.le, Real.div_rpow d hd.le,
        ← kp u.2.1, ← kp (zo.mpr u.2.2),
        mul_one_div_cancel b.ne', rpow_one, rpow_one]
    have g : (u.1 ^ a + (1 - u.1) ^ a) ^ (1 / a) ≠ 0 :=
      (jd hd (1 / a)).ne'
    field_simp; ring)
  right_inv u := qb (by
    dsimp only [kF]
    have h : 0 < 1 / a := one_div_pos.mpr b
    have hd := jK (1 / a) u
    have f : 0 ≤ u.1 ^ (1 / a) := zK u.2.1 _
    have d : 0 ≤ (1 - u.1) ^ (1 / a) := zK (zo.mpr u.2.2) _
    have c : 1 - u.1 ^ (1 / a) / (u.1 ^ (1 / a) + (1 - u.1) ^ (1 / a)) =
        (1 - u.1) ^ (1 / a) / (u.1 ^ (1 / a) + (1 - u.1) ^ (1 / a)) := by field_simp; ring
    change (u.1 ^ (1 / a) / (u.1 ^ (1 / a) + (1 - u.1) ^ (1 / a))) ^ a /
      ((u.1 ^ (1 / a) / (u.1 ^ (1 / a) + (1 - u.1) ^ (1 / a))) ^ a +
       (1 - u.1 ^ (1 / a) / (u.1 ^ (1 / a) + (1 - u.1) ^ (1 / a))) ^ a) = u.1
    rw [c, Real.div_rpow f hd.le, Real.div_rpow d hd.le,
        ← kp u.2.1, ← kp (zo.mpr u.2.2),
        one_div_mul_cancel b.ne', rpow_one, rpow_one]
    have g : (u.1 ^ (1 / a) + (1 - u.1) ^ (1 / a)) ^ a ≠ 0 := (jd hd a).ne'
    field_simp; ring)
  continuous_toFun := k9 b
  continuous_invFun := k9 (one_div_pos.mpr b)
private theorem kw {b : qa} (a : 0 < b) (u v : qI) :
    (qk (xM a) x2 (u, v)).1 =
      if u.1 = 1 ∨ v.1 = 1 then 1
      else
        let z := ((u.1 / (1 - u.1)) ^ (1 / b) + (v.1 / (1 - v.1)) ^ (1 / b)) ^ b
        z / (1 + z) := by
 have t:0<1/b:=one_div_pos.mpr a
 have c : ∀w:qI,w.1=1→(xM a).symm w=i1:=fun w hw=>qb (by
  change w.1^(1/b)/(w.1^(1/b)+(1-w.1)^(1/b))=1
  rw[hw,xP,Real.one_rpow,Real.zero_rpow t.ne',add_zero,div_one])
 have j:xM a i1=i1:=qb (by
  change (1:qa)^b/((1:qa)^b+(1-1)^b)=1
  rw[xP,Real.one_rpow,Real.zero_rpow a.ne',add_zero,div_one])
 have o:qA x2 i1:=fun w=> ⟨qb (by
  change (qB (qB.symm i1+qB.symm w)).1=1;have hi:qB.symm i1 = ⊤ := qB.injective (by simp;rfl)
  rw[hi,top_add];rfl),
  qb (by
   change (qB (qB.symm w+qB.symm i1)).1=1;have hi:qB.symm i1 = ⊤ := qB.injective (by simp;rfl)
   rw[hi,add_top];rfl)⟩
 by_cases q:u.1=1∨v.1=1
 · rw[qO q]
   change (xM a (x2 ((xM a).symm u,(xM a).symm v))).1=1
   have n:x2 ((xM a).symm u,(xM a).symm v)=i1:=by
    rcases q with hu|s
    · rw[c u hu];exact(o _).1
    · rw[c v s];exact(o _).2
   rw[n,j];rfl
 · rw[zL q]
   have g:u.1<1:=qy u.2.2 fun h=>q (zA h);have k:v.1<1:=qy v.2.2 fun h=>q (z1 h)
   have f : ∀w:qI,w.1<1 →((xM a).symm w).1<1 ∧((xM a).symm w).1/(1-((xM a).symm w).1) =
    (w.1/(1-w.1))^(1/b):=fun w hw=>by
    have hd:=jK (1/b) w;have y:0<(1-w.1)^(1/b):=jd (zH.mpr hw) _
    have s:((xM a).symm w).1 =w.1^(1/b)/(w.1^(1/b)+(1-w.1)^(1/b)):=rfl
    refine⟨by rw[s,k4 hd];linarith,?_⟩
    have i:1-w.1^(1/b)/(w.1^(1/b)+(1-w.1)^(1/b)) =
     (1-w.1)^(1/b)/(w.1^(1/b)+(1-w.1)^(1/b)):=by field_simp;ring
    rw[s,i,div_div_div_cancel_right₀ hd.ne',Real.div_rpow w.2.1 (zH.mpr hw).le]
   have r:=f u g;have m:=f v k;let S:=(u.1/(1-u.1))^(1/b)+(v.1/(1-v.1))^(1/b)
   have p:0≤S:=vy (zK (qV u.2.1 (zH.mpr g).le) _) (zK (qV v.2.1 (zH.mpr k).le) _)
   have l:(x2 ((xM a).symm u,(xM a).symm v)).1 =
    S/(1+S):=by
    change (qB (qB.symm ((xM a).symm u) +qB.symm ((xM a).symm v))).1=S/(1+S)
    have A:qB.symm ((xM a).symm u) =
     ENNReal.ofReal ((u.1/(1-u.1))^(1/b)):=by
     change (if ((xM a).symm u).1=1 then _ else _)=_;rw[zL r.1.ne,r.2]
    have y:qB.symm ((xM a).symm v) =
     ENNReal.ofReal ((v.1/(1-v.1))^(1/b)):=by
     change (if ((xM a).symm v).1=1 then _ else _)=_;rw[zL m.1.ne,m.2]
    rw[A,y,←ENNReal.ofReal_add (zK (qV u.2.1 (zH.mpr g).le) _) (zK (qV v.2.1 (zH.mpr k).le) _)]
    change (if ENNReal.ofReal S = ⊤ then (i1:qI) else ⟨_,_⟩).1=S/(1+S);rw[zL vL];dsimp only;rw[xL p]
   change (kF b (x2 ((xM a).symm u,(xM a).symm v))).1=_;dsimp only[kF];rw[l]
   have i:1-S/(1+S)=1/(1+S):=by field_simp;ring
   have d:0<1+S:=by linarith
   rw[i,Real.div_rpow p d.le,Real.div_rpow qx d.le,Real.one_rpow];have x:(1+S)^b≠0:=(jd d b).ne'
   rw[←add_div,div_div_div_cancel_right₀ x,add_comm (S^b) 1]
private noncomputable def zy (a : qa) : zY 0 1 :=
  if hσ : 0 < a then
    { toFun := fun p =>
        if p.1.1 = 1 ∨ p.2.1 = 1 then i1
        else
          let x := p.1.1 / (1 - p.1.1)
          let y := p.2.1 / (1 - p.2.1)
          let z := (x ^ (1 / a) + y ^ (1 / a)) ^ a
          ⟨z / (1 + z), by
            have b : 0 ≤ z := zK (vy
              (zK (qV p.1.2.1 (zo.mpr p.1.2.2)) _)
              (zK (qV p.2.2.1 (zo.mpr p.2.2.2)) _)) _
            exact qV b (by linarith),
           by
            have b : 0 ≤ z := zK (vy
              (zK (qV p.1.2.1 (zo.mpr p.1.2.2)) _)
              (zK (qV p.2.2.1 (zo.mpr p.2.2.2)) _)) _
            exact (zW (by linarith)).mpr (by linarith)⟩
      continuous_toFun := (qk (xM hσ) x2).continuous.congr
        fun ⟨u, v⟩ => qb (by
          rw [kw hσ u v]; split_ifs <;> rfl) }
  else qW
private theorem ko : (∀ d : qa, 0 < d → (∃ φ : qI ≃ₜ qI, qk φ za = zy d) ∧
 qK (zy d) i0 ∧ zD (zy d) ∧ qA (zy d) i1 ∧ dist (zy d) qW =
 ((2 : qa) ^ (d / 2) - 1) / ((2 : qa) ^ (d / 2) + 1)) ∧ Tendsto (fun d : qa => zy d)
 (nhdsWithin 0 (Set.Ioi 0)) (nhds qW) := by
 have r : ∀d:qa,0<d →(∃φ:qI≃ₜqI,qk φ za=zy d) ∧dist (zy d) qW =
  ((2:qa)^(d/2)-1)/((2:qa)^(d/2)+1):=fun d hσ=>by
  have j : ∀u v:qI,(zy d (u,v)).1 =if u.1=1∨v.1=1 then 1
   else
    let z:=((u.1/(1-u.1))^(1/d)+(v.1/(1-v.1))^(1/d))^d
    z/(1+z):=fun u v=>by
   dsimp only[zy];rw[jA hσ];change (if _ then i1 else _).1=_;split_ifs<;>rfl
  have G : ∃φ:qI≃ₜqI,qk φ za=zy d:=by
   obtain⟨J,_,s⟩:=vN;refine⟨J.trans (xM hσ),?_⟩
   ext⟨u,v⟩;rw[j u v,←kw hσ u v,←s]
   simp only[qk,ContinuousMap.coe_mk,Homeomorph.trans_apply,symm_trans_apply]
  have hq:(1:qa)<(2:qa)^(d/2):=Real.one_lt_rpow (by norm_num) (x4 hσ)
  let B:=((2:qa)^(d/2)-1)/((2:qa)^(d/2)+1);have n:0≤B:=qV (by linarith) (by linarith)
  have L:dist (zy d) qW=B:=by
   apply qZ
   · refine(zc n).mpr fun⟨u,v⟩=> ?_
     change |(zy d (u,v)).1-max u.1 v.1| ≤ B;rw[j u v];split_ifs with o
     · rcases o with Z|hv
       · rw[Z,qm v.2.2,xP,x5];exact n
       · rw[hv,qf u.2.2,xP,x5];exact n
     · have t:u.1<1:=qy u.2.2 fun h=>o (zA h)
       have A:v.1<1:=qy v.2.2 fun h=>o (z1 h);let x:=u.1/(1-u.1);let y:=v.1/(1-v.1)
       have ae:0≤x:=qV u.2.1 (zH.mpr t).le;have a5:0≤y:=qV v.2.1 (zH.mpr A).le
       have D : ∀w:qI,w.1<1→w.1=(w.1/(1-w.1))/(1+w.1/(1-w.1)):=
        fun w hw=>by have:1-w.1≠0:=(zH.mpr hw).ne';field_simp;ring
       have k : ∀a b:qa,0≤a → a≤b →
        let z:=(a^(1/d)+b^(1/d))^d
        |z/(1+z)-b/(1+b)| ≤ B:=fun a b ha K=>by
        intro z;rcases q3 (ha.trans K) with R|i
        · have a8:a=0:=qZ (K.trans R.symm.le) ha
          dsimp only[z];rw[a8,←R,Real.zero_rpow (one_div_pos.mpr hσ).ne',
           add_zero,Real.zero_rpow hσ.ne',zero_div,xP,x5]
          exact n
        · have p:b≤z:=by
           have o:b=(b^(1/d))^d:=by
            rw[←kp i.le,one_div_mul_cancel hσ.ne',rpow_one]
           conv_lhs=>rw[o]
           exact rpow_le_rpow (zK i.le _) (le_add_of_nonneg_left (zK ha _)) hσ.le
          have M:z≤(2:qa)^d*b:=by
           have a3:a^(1/d)≤b^(1/d):=rpow_le_rpow ha K (one_div_pos.mpr hσ).le
           calc z≤(2*b^(1/d))^d:=rpow_le_rpow
                 (vy (zK ha _) (zK i.le _))
                 (by linarith) hσ.le
             _=(2:qa)^d*(b^(1/d))^d:=mul_rpow (by norm_num) (zK i.le _)
             _=(2:qa)^d*b:=by
                 rw[←kp i.le,one_div_mul_cancel hσ.ne',rpow_one]
          have ak:0≤z:=i.le.trans p;let c:=z/b;have W:1≤c:=(one_le_div i).mpr p
          have a2:c≤(2:qa)^d:=(div_le_iff₀ i).mpr M;have aa:z=c*b:=(div_mul_cancel₀ z i.ne').symm
          have m:0≤z/(1+z)-b/(1+b):=by
           rw[div_sub_div _ _ (by linarith) (by linarith)];exact qV (by nlinarith) (by positivity)
          rw[zi m,aa];let sc:=Real.sqrt c;have l:sc*sc=c:=Real.mul_self_sqrt (qx.trans W)
          have af:1≤sc:=by
           rw[←Real.sqrt_one];exact Real.sqrt_le_sqrt W
          have ah:sc≤(2:qa)^(d/2):=by
           have O:(2:qa)^d=(2:qa)^(d/2)*(2:qa)^(d/2):=by
            rw[←rpow_add zero_lt_two];congr 1;ring
           rw[←Real.sqrt_mul_self (by positivity:(0:qa)≤(2:qa)^(d/2))]
           exact Real.sqrt_le_sqrt (O▸a2)
          have Y:c*b/(1+c*b)-b/(1+b)≤(sc-1)/(sc+1):=by
           have ag:0<sc:=Real.sqrt_pos.mpr (by linarith)
           have Q:0<1+c*b:=by nlinarith
           have P:c*b/(1+c*b)-b/(1+b) =
            (c-1)*b/((1+c*b)*(1+b)):=by field_simp;ring
           rw[P,div_le_div_iff₀ (mul_pos Q (by linarith)) (by linarith)]
           have S:(c-1)*b/((1+c*b)*(1+b))≤(sc-1)/(sc+1):=by
            rw[div_le_div_iff₀ (by positivity) (by linarith),←l]
            have:(sc-1)*((1+sc*sc*b)*(1+b)) - (sc*sc-1)*b*(sc+1) =
             (sc-1)*(1-sc*b)^2:=by ring
            nlinarith [sq_nonneg (1-sc*b)]
           linarith [(div_le_div_iff₀ (by positivity) (by linarith)).mp S]
          have C:(sc-1)/(sc+1)≤B:=by
           dsimp[B];rw[div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
          calc c*b/(1+c*b)-b/(1+b)
              = (c-1)*b/((1+c*b)*(1+b)):=by
                have ai:1+c*b≠0:=by positivity
                have aj:1+b≠0:=by positivity
                field_simp;ring
            _≤(sc-1)/(sc+1):=by
                rw[div_le_div_iff₀ (by positivity) (by linarith),←l];nlinarith [sq_nonneg (1-sc*b)]
            _≤B:=C
       rcases qv u.1 v.1 with ac|ad
       · have a0:x≤y:=by
          dsimp[x,y];rw[div_le_div_iff₀ (zH.mpr t) (zH.mpr A)];nlinarith
         have F:=k x y ae a0;dsimp only at F;rw[qf ac];rw[←D v A] at F;exact F
       · have a7:y≤x:=by
          dsimp[x,y];rw[div_le_div_iff₀ (zH.mpr A) (zH.mpr t)];nlinarith
         have F:=k y x a5 a7;dsimp only at F;rw[qm ad];rw[←D u t,add_comm (y^(1/d))] at F;exact F
   · let q:=(2:qa)^(d/2)
     have I:0<q:=by positivity
     let u:qI:=⟨1/(1+q),by positivity,(zW (by linarith)).mpr (by linarith)⟩
     have hd:=qT (f:=zy d) (g:=qW) (u,u);change |(zy d (u,u)).1-max u.1 u.1| ≤ _ at hd
     have X:0<1+q:=by linarith
     have E:u.1≠1:=fun h=>by
      have:(1:qa)=1+q:=(div_eq_one_iff_eq X.ne').mp h;linarith
     have H:u.1/(1-u.1)=q⁻¹ := by
      change (1/(1+q))/(1-1/(1+q))=q⁻¹
      have ab:1-1/(1+q)=q/(1+q):=by field_simp;ring
      rw[ab,div_div_div_cancel_right₀ X.ne',one_div]
     have N:((q⁻¹)^(1/d)+(q⁻¹)^(1/d))^d=q:=by
      have o:(2*(q⁻¹)^(1/d))^d=(2:qa)^d*((q⁻¹)^(1/d))^d:=
       mul_rpow zero_le_two (zK (inv_nonneg.mpr I.le) _)
      rw[←two_mul,o,←kp (inv_nonneg.mpr I.le),one_div_mul_cancel hσ.ne',rpow_one]
      have S:(2:qa)^d=q*q:=by
       dsimp[q];rw[←rpow_add zero_lt_two];congr 1;ring
      rw[S,mul_assoc,mul_inv_cancel₀ I.ne',mul_one]
     rw[j u u,zL (fun h=>h.elim E E),vQ] at hd;dsimp only at hd;rw[H,N] at hd
     have U:q/(1+q)-u.1=B:=by change q/(1+q)-1/(1+q)=(q-1)/(q+1);field_simp;ring
     rwa[U,zi n] at hd
  exact⟨G,L⟩
 refine⟨fun d hσ=> ?_,?_⟩
 · obtain⟨⟨φ,hφ⟩,hd⟩:=r d hσ
   have h0:φ i0=i0:=by
    have:zy d (i0,i1)=i1:=qb (by
     simp[zy,hσ,i1])
    have Z:qK (zy d) (φ i0):=hφ▸qG φ xn;have hz:qA (zy d) (φ i1):=hφ▸zj φ xf;rcases z2 Z with h|h
    · exact qb h
    · exfalso
      have o:φ i0=i1:=qb h;have S:zy d (i1,i0)=i0:=o▸(Z.2 i0).1
      have h3:zy d (i1,i0)=i1:=qb (by simp[zy,hσ,i1]);exact zero_ne_one (qq qn (S.symm.trans h3))
   have o:φ i1=i1:=by
    have hz:qA (zy d) (φ i1):=hφ▸zj φ xf
    exact vx hz fun x=> ⟨qb (by simp[zy,hσ,i1]),
     qb (by simp[zy,hσ,i1])⟩
   exact⟨⟨φ,hφ⟩,hφ▸h0▸qG φ xn,hφ▸xj φ j3,hφ▸o▸zj φ xf,hd⟩
 · rw[vB];intro ε a4
   have hf:Continuous (fun d:qa=>((2:qa)^(d/2)-1)/((2:qa)^(d/2)+1)):=
    have V:Continuous (fun d:qa=>(2:qa)^(d/2)):=(Real.continuous_exp.comp ((zP.div_const 2).mul
     (qe:Continuous fun _:qa=>Real.log 2))).congr
     fun d=>by change Real.exp (d/2*Real.log 2)=_;rw[rpow_def_of_pos zero_lt_two,mul_comm]
    (V.sub qe).div (V.add qe) (fun d=>ne_of_gt (add_pos (jd zero_lt_two (d/2)) vt))
   have a6:((2:qa)^((0:qa)/2)-1)/((2:qa)^((0:qa)/2)+1)=0:=by norm_num
   obtain⟨δ,a9,a1⟩:=vR.mp (hf.continuousAt (x:=0)) ε a4;refine⟨δ,a9,fun d hσ hd=> ?_⟩
   have T:0<d:=hσ;rw[(r d T).2];have hc:=a1 hd;rw[a6,vj,sub_zero] at hc
   exact(le_abs_self _).trans_lt hc
private theorem kK : xv ∈ zJ {m : zY 0 1 | ∃ φ : qI ≃ₜ qI, qk φ za = m} := by
 rw[zb];intro ε X;let f:=min (1/2) (ε/2);have i:0 < f:=vA (by norm_num) (x4 X)
 have a6:f<1:=(ql _ _).trans_lt (by norm_num);let c:=1-f
 have L:0<c:=by dsimp[c];linarith
 let d:vi ≃o qI:=
  { toFun := fun t : vi =>
      if t = ⊤ then i1
      else if htc:t.toReal≤c then
        ⟨t.toReal,zh,by dsimp[c] at htc;linarith⟩
      else
        ⟨c+f*(1-Real.exp (-(t.toReal-c))),vy L.le (zk i.le (zo.mpr (jP.mpr (by linarith)))),
          by
            have:f*(1-Real.exp (-(t.toReal-c))) ≤ f:=zr i.le (by linarith [v9 (-(t.toReal-c))])
            dsimp[c];linarith⟩
    invFun:=fun u:qI=> if u.1=1 then ⊤
      else if u.1≤c then ENNReal.ofReal u.1
      else ENNReal.ofReal (c-Real.log ((1-u.1)/f))
    left_inv:=fun t=>by
      by_cases P:t = ⊤
      · simp[P,i1]
      · simp only[P,↓reduceIte]
        by_cases k:t.toReal≤c
        · have v:t.toReal≠1:=by linarith
          simp[k,v,ENNReal.ofReal_toReal P]
        · have D:=qH k
          have H:0<Real.exp (-(t.toReal-c))∧Real.exp (-(t.toReal-c))<1:=
            ⟨v9 _,exp_lt_one_iff.mpr (by linarith)⟩
          have v:c+f*(1-Real.exp (-(t.toReal-c)))≠1:=by
            dsimp[c];intro h;nlinarith [H.1]
          have C : ¬c+f*(1-Real.exp (-(t.toReal-c)))≤c:=kr.mpr (by nlinarith [H.2])
          have T:(1-(c+f*(1-Real.exp (-(t.toReal-c)))))/f =
              Real.exp (-(t.toReal-c)):=by dsimp[c];field_simp;ring
          simp only[k,↓reduceDIte,v,C,↓reduceIte,T,Real.log_exp]
          rw[show c - -(t.toReal-c)=t.toReal by ring,ENNReal.ofReal_toReal P]
    right_inv:=fun u=>by
      by_cases l:u.1=1
      · exact qb (by simp[l,i1])
      · simp only[l,↓reduceIte]
        by_cases k:u.1≤c
        · apply qb
          simp[k,ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal u.2.1]
        · have D:=qH k
          have N:u.1<1:=qy u.2.2 l
          have O:0<(1-u.1)/f∧(1-u.1)/f<1:=⟨k0 (zH.mpr N) i,(k4 i).mpr (by dsimp[c] at D;linarith)⟩
          have Q:Real.log ((1-u.1)/f)<0:=Real.log_neg O.1 O.2
          have a1:0≤c-Real.log ((1-u.1)/f):=by linarith
          have Y : ¬c-Real.log ((1-u.1)/f)≤c:=by linarith
          apply qb
          simp only[k,ENNReal.ofReal_ne_top,↓reduceIte,ENNReal.toReal_ofReal a1,Y,↓reduceDIte]
          rw[show -(c-Real.log ((1-u.1)/f)-c)=Real.log ((1-u.1)/f) by ring,
              Real.exp_log O.1]
          dsimp[c];field_simp;ring
    map_rel_iff':=fun {a b}=>by
      have I : ∀x y:qa,0≤x→x≤y →(if x≤c then x else c+f*(1-Real.exp (-(x-c)))) ≤
          (if y≤c then y else c+f*(1-Real.exp (-(y-c)))):=fun x y _ r=>by
        split_ifs with Z R R
        · exact r
        · have:0≤1-Real.exp (-(y-c)):=zo.mpr (jP.mpr (by linarith));linarith [zk i.le this]
        · linarith
        · have:Real.exp (-(y-c))≤Real.exp (-(x-c)):=jo.mpr (by linarith);nlinarith
      have E : ∀x y:qa,0≤x→x<y →(if x≤c then x else c+f*(1-Real.exp (-(x-c)))) <
          (if y≤c then y else c+f*(1-Real.exp (-(y-c)))):=fun x y _ r=>by
        split_ifs with Z R R
        · exact r
        · have:0<1-Real.exp (-(y-c)):=zH.mpr (exp_lt_one_iff.mpr (by linarith))
          linarith [mul_pos i this]
        · linarith
        · have:Real.exp (-(y-c))<Real.exp (-(x-c)):=exp_lt_exp.mpr (by linarith);nlinarith
      constructor
      · intro h;by_contra D;have S:=qH D
        change (if a = ⊤ then i1 else _).1≤(if b = ⊤ then i1 else _).1 at h
        have F:b ≠ ⊤ := ne_top_of_lt S;by_cases w:a = ⊤
        · simp only[w,F,↓reduceIte,i1] at h
          split_ifs at h with a8
          · linarith
          · have:f*(1-Real.exp (-(b.toReal-c))) < f:=
              mul_lt_of_lt_one_right i (by linarith [v9 (-(b.toReal-c))])
            dsimp[c] at h;linarith
        · simp only[w,F,↓reduceIte] at h
          have A:b.toReal<a.toReal:=(ENNReal.toReal_lt_toReal F w).mpr S
          have W:=E b.toReal a.toReal zh A;split_ifs at h W<;>linarith
      · intro h
        change (if a = ⊤ then i1 else _).1≤(if b = ⊤ then i1 else _).1;by_cases F:b = ⊤
        · simp only[F,↓reduceIte,i1]
          by_cases w:a = ⊤
          · simp[w]
          · simp only[w,↓reduceIte];split_ifs
            · linarith
            · have:f*(1-Real.exp (-(a.toReal-c))) ≤ f:=zr i.le (by linarith [v9 (-(a.toReal-c))])
              dsimp[c];linarith
        · have w:a ≠ ⊤ := ne_top_of_le_ne_top F h
          simp only[w,F,↓reduceIte];have G:=I a.toReal b.toReal zh ((j6 w F).mpr h)
          split_ifs at G ⊢ <;> exact G}
 let g:vi≃ₜqI:=d.toHomeomorph;obtain⟨s,_,B⟩:=vN;let χ:=qB.symm.trans g;let m':=qk (s.trans χ) za
 refine⟨m',⟨s.trans χ,rfl⟩,jE ((zc i.le).mpr fun⟨x,y⟩=> ?_) ((qR _ _).trans_lt (kQ X))⟩
 rw[j2];have a5:m' (x,y)=g (g.symm x+g.symm y):=by
  have:m'=qk χ x2:=by
   dsimp[m'];rw[←B];ext p;simp[qk,Homeomorph.trans_apply]
  rw[this];simp[qk,χ,x2]
 rw[a5];change |(g (g.symm x+g.symm y)).1-min 1 (x.1+y.1)| ≤ f
 have n : ∀t:vi,ENNReal.ofReal c≤t → c≤(g t).1:=fun t P=>by
  have a2:(g (ENNReal.ofReal c)).1=c:=by
   change (d.toFun (ENNReal.ofReal c)).1=c;dsimp only[d];rw[zL vL,jA (by rw[xL L.le])];exact xL L.le
  rw[←a2];change g (ENNReal.ofReal c) ≤ g t;exact d.monotone P
 have q : ∀u:qI,c≤u.1→ENNReal.ofReal c ≤ g.symm u:=fun u hu=>by
  by_cases l:u.1=1
  · change ENNReal.ofReal c≤d.invFun u;dsimp only[d];rw[qO l];exact le_top
  · change ENNReal.ofReal c≤d.invFun u;dsimp only[d];rw[zL l]
    split_ifs with k
    · exact ENNReal.ofReal_le_ofReal hu
    · have O:0<(1-u.1)/f∧(1-u.1)/f<1:=⟨k0 (zH.mpr (qy u.2.2 l)) i,
       (k4 i).mpr (by dsimp[c] at k;linarith)⟩
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_neg O.1 O.2])
 by_cases j:x.1≤c∧y.1≤c∧x.1+y.1≤c
 · have a4:x.1≠1:=by linarith [j.1]
   have a0:y.1≠1:=by linarith [j.2.1]
   have J:g.symm x=ENNReal.ofReal x.1:=by
    change d.invFun x=_;dsimp only[d];rw[zL a4,qO j.1]
   have K:g.symm y=ENNReal.ofReal y.1:=by
    change d.invFun y=_;dsimp only[d];rw[zL a0,qO j.2.1]
   rw[J,K,←ENNReal.ofReal_add x.2.1 y.2.1];have a3:(g (ENNReal.ofReal (x.1+y.1))).1=x.1+y.1:=by
    change (d.toFun (ENNReal.ofReal (x.1+y.1))).1=_;dsimp only[d];have A:=xL (vy x.2.1 y.2.1)
    rw[zL vL,jA (A.symm▸j.2.2)];exact A
   rw[a3,qh (by linarith [j.2.2]),xP,x5];exact i.le
 · have M:c≤(g (g.symm x+g.symm y)).1∧c≤min 1 (x.1+y.1):=by
    by_cases Z:c≤x.1
    · exact⟨n _ ((q x Z).trans le_self_add),ze (by dsimp[c];linarith) (by linarith [y.2.1])⟩
    · by_cases R:c≤y.1
      · exact⟨n _ ((q y R).trans le_add_self),ze (by dsimp[c];linarith) (by linarith [x.2.1])⟩
      · have V:x.1≤c:=(qH Z).le
        have U:y.1≤c:=(qH R).le;have r:c<x.1+y.1:=qH fun h=>j ⟨V,U,h⟩
        have J:g.symm x=ENNReal.ofReal x.1:=by
         change d.invFun x=_;dsimp only[d];rw[zL (by linarith:x.1≠1),qO V]
        have K:g.symm y=ENNReal.ofReal y.1:=by
         change d.invFun y=_;dsimp only[d];rw[zL (by linarith:y.1≠1),qO U]
        exact⟨n _ (by rw[J,K,←ENNReal.ofReal_add x.2.1 y.2.1];exact ENNReal.ofReal_le_ofReal r.le),
         ze (by dsimp[c];linarith) r.le⟩
   have l:=(g (g.symm x+g.symm y)).2.2;have a7:min 1 (x.1+y.1)≤1:=ql _ _
   rw[jq];dsimp[c] at M;constructor<;>linarith
private theorem kI : za ∈ zJ {m : zY 0 1 | ∃ φ : qI ≃ₜ qI, qk φ xv = m} := by
 rw[zb];intro S E;let b:=min (1/2) (S/2);have d:0<b:=vA (by norm_num) (x4 E);let A:= -Real.log b
 have T:0<A:=neg_pos.mpr (Real.log_neg d ((ql _ _).trans_lt (by norm_num)))
 have a:Real.exp (-A)=b:=by dsimp[A];rw[neg_neg,Real.exp_log d]
 let c:=1-b
 have W:0<c:=by dsimp[c];linarith [ql (1/2) (S/2)]
 let f (u:qI):qI:=if hu12:u.1≤1/2 then
  ⟨1-Real.exp (-2*A*u.1),zo.mpr (jP.mpr (by nlinarith [u.2.1])),
   by linarith [v9 (-2*A*u.1)]⟩
  else
   ⟨c+b*(2*u.1-1),
    by have:0≤b*(2*u.1-1):=zk d.le (by linarith);linarith,
    by
     have:b*(2*u.1-1)≤b:=zr d.le (by linarith [u.2.2])
     dsimp[c];linarith⟩
 have N:Continuous f:=by
  have s:Continuous (fun u:qI=>1-Real.exp (-2*A*u.1)):=
   qe.sub (Real.continuous_exp.comp (qe.mul qc))
  have F:Continuous (fun u:qI=>c+b*(2*u.1-1)):=qe.add (qe.mul ((qe.mul qc).sub qe))
  have J : ∀u:qI,u.1=1/2→1-Real.exp (-2*A*u.1)=c+b*(2*u.1-1):=by
   intro u p;rw[p,show -2*A*(1/2) = -A by ring,a];dsimp[c];ring
  refine qi (zF.mpr fun u=> ?_) _
  have C : ∀v:qI,(f v).1 =
   if v.1≤1/2 then 1-Real.exp (-2*A*v.1) else c+b*(2*v.1-1):=by
   intro v;dsimp[f];split_ifs<;>rfl
  suffices ContinuousAt (fun v:qI=>
   if v.1≤1/2 then 1-Real.exp (-2*A*v.1) else c+b*(2*v.1-1)) u from
   this.congr (xt fun v=>(C v).symm)
  rcases vC u.1 (1/2) with t|h0|o
  · exact(s.continuousAt (x:=u)).congr
     ((qc.continuousAt.eventually (je t)).mono fun v (n:v.1<1/2)=>(qO n.le).symm)
  · rw[ContinuousAt,qO h0.le,q7];intro Q B
    have H:=(q7.mp (s.continuousAt (x:=u))) Q B;have G:=(q7.mp (F.continuousAt (x:=u))) Q B
    refine(H.and G).mono fun v ⟨O,K⟩=> ?_
    split_ifs
    · exact O
    · exact(J u h0)▸K
  · exact(F.continuousAt (x:=u)).congr
     ((qc.continuousAt.eventually (v1 o)).mono fun v (n:1/2<v.1)=>(zL (kr.mpr n)).symm)
 have D:zV (fun u:qI=>(f u).1):=fun h i p=>by
  have t:h.1 < i.1:=qF.mpr p;dsimp[f];split_ifs with H G G
  · linarith [exp_lt_exp.mpr (show -2*A*i.1 < -2*A*h.1 by nlinarith)]
  · have R:1-Real.exp (-2*A*h.1)≤c:=by
     have:=jo.mpr (show -A ≤ -2*A*h.1 by nlinarith);rw[a] at this;dsimp[c];linarith
    linarith [mul_pos d (show (0:qa)<2*i.1-1 by linarith)]
  · linarith
  · nlinarith
 have P:f i0=i0:=qb (by simp[f,i0])
 have L:f i1=i1:=qb (by
  dsimp only[f];rw[dif_neg (by change ¬(1:qa)≤1/2;norm_num)];change c+b*(2*1-1)=1;dsimp[c];ring)
 let φ:=v6 f N D P L;have r : ∀u,φ u=f u:=fun _=>rfl
 refine⟨qk φ xv,⟨φ,rfl⟩,jE ((zc d.le).mpr fun⟨x,y⟩=> ?_) ((qR _ _).trans_lt (kQ E))⟩
 rw[j2];obtain⟨u,rfl⟩ : ∃u,φ u=x:=⟨φ.symm x,φ.apply_symm_apply x⟩
 obtain⟨v,rfl⟩ : ∃v,φ v=y:=⟨φ.symm y,φ.apply_symm_apply y⟩;have q:qk φ xv (φ u,φ v)=f (xv (u,v)):=by
  change φ (xv (φ.symm (φ u),φ.symm (φ v)))=_;rw[φ.symm_apply_apply,φ.symm_apply_apply];exact r _
 rw[q,r u,r v];change |(f (xv (u,v))).1-(za (f u,f v)).1| ≤ b
 have g : ∀w:qI,1/2≤w.1 → c≤(f w).1:=fun w hw=>by
  have M:(f ⟨1/2,by norm_num,by norm_num⟩).1=c:=by
   dsimp only[f];rw[jA (by norm_num:(1/2:qa)≤1/2)];change 1-Real.exp (-2*A*(1/2))=1-b
   rw[show -2*A*(1/2) = -A by ring,a]
  rw[←M];exact D.monotone (qP.mp hw)
 by_cases l:u.1+v.1≤1/2
 · have p:u.1≤1/2:=by linarith [v.2.1]
   have n:v.1≤1/2:=by linarith [u.2.1]
   have k:min 1 (u.1+v.1)=u.1+v.1:=qh (by linarith)
   have U:(f (xv (u,v))).1=1-Real.exp (-2*A*(u.1+v.1)):=by
    change (f ⟨min 1 (u.1+v.1),ze qx (vy u.2.1 v.2.1),ql _ _⟩).1=_
    dsimp only[f];rw[jA (k.symm▸l)];dsimp only;rw[k]
   have V:(za (f u,f v)).1=1-Real.exp (-2*A*(u.1+v.1)):=by
    dsimp only[za,ContinuousMap.coe_mk,f];rw[jA p,jA n];dsimp only
    have : -2*A*(u.1+v.1)=(-2*A*u.1)+(-2*A*v.1):=by ring
    rw[this,Real.exp_add];ring
   rw[U,V,xP,x5];exact d.le
 · have o:=qH l
   have H:c≤(f (xv (u,v))).1:=g _ (ze (by norm_num) o.le);have G:c≤(za (f u,f v)).1:=by
    by_cases j:1/2≤max u.1 v.1
    · rcases max_choice u.1 v.1 with h'|h'
      · exact(g u (h'▸j)).trans ((qp _ _).trans ((vg xn xf).2.1 (f u) (f v)))
      · exact(g v (h'▸j)).trans ((zT _ _).trans ((vg xn xf).2.1 (f u) (f v)))
    · have p:u.1≤1/2:=(qp _ _).trans (v8 j)
      have n:v.1≤1/2:=(zT _ _).trans (v8 j)
      dsimp only[za,ContinuousMap.coe_mk,f];rw[jA p,jA n];dsimp only
      have I:1-Real.exp (-2*A*u.1)+(1-Real.exp (-2*A*v.1)) -
       (1-Real.exp (-2*A*u.1))*(1-Real.exp (-2*A*v.1)) =
       1-Real.exp (-2*A*(u.1+v.1)):=by
       rw[show -2*A*(u.1+v.1)=(-2*A*u.1)+(-2*A*v.1) by ring,
        Real.exp_add];ring
      rw[I];have:=jo.mpr (show -2*A*(u.1+v.1) ≤ -A by nlinarith);rw[a] at this;dsimp[c];linarith
   rw[jq];dsimp[c] at H G;constructor<;>linarith [(f (xv (u,v))).2.2,(za (f u,f v)).2.2]
private noncomputable def zX (c : qa) : zY 0 1 :=
 ja (E:=({0,c,1} : Set qa)) (xT.union (xT.union xT)) (zA rfl) (z1 (z1 rfl)) (fun _=>false)
private theorem j8 {c : qa} (H : 0 < c) (B : c < 1) : zX c ∈
 zJ {m : zY 0 1 | ∃ φ : qI ≃ₜ qI, qk φ za = m} := by
 rw[zb];intro ε b0;let J:=min (c/2) (ε/4);have ak:0<J:=vA (x4 H) (by linarith)
 let A:=max 1 (-Real.log (J/c));have a2:0<A:=lt_of_lt_of_le vt (qp _ _)
 have aT:c*Real.exp (-A)≤J:=by
  have : -A≤Real.log (J/c):=by linarith [zT 1 (-Real.log (J/c))]
  have S:=jo.mpr this;rw[Real.exp_log (k0 ak H)] at S;exact(le_div_iff₀' H).mp S
 let j:=c*(1-Real.exp (-A))
 have Z:c-J≤j∧j<c∧0<j:=
  ⟨by dsimp[j];linarith,
      by dsimp[j];nlinarith [v9 (-A)],
      by dsimp[j];linarith [ql (c/2) (ε/4)]⟩
 let M:=3*A/J;have C:0<M:=k0 (by linarith) ak
 have a1:3*A/M=J:=by dsimp[M];field_simp
 let i (t:qa):qa:=if t≤A then c*(1-Real.exp (-t))
  else if t≤3*A then j+(c-j)*((t-A)/(2*A))
  else c+(1-c)*(1-Real.exp (-((t-3*A)/M)))
 have n : ∀s t:qa,0≤s → s<t→i s < i t:=fun s t _ a3=>by
  have h1 : ∀u:qa,u≤A → c*(1-Real.exp (-u))≤j:=fun u hu=>by
   dsimp[j];nlinarith [jo.mpr (neg_le_neg hu)]
  have S : ∀u:qa,A≤u→u≤3*A →j≤j+(c-j)*((u-A)/(2*A)) ∧j+(c-j)*((u-A)/(2*A))≤c:=fun u ao b3=>
   ⟨kl (zk (by linarith) (qV (by linarith) (by linarith))),
    by have:(c-j)*((u-A)/(2*A))≤c-j:=
        zr (by linarith) ((zW (by linarith)).mpr (by linarith))
       linarith⟩
  have h3 : ∀u:qa,3*A<u → c<c+(1-c)*(1-Real.exp (-((u-3*A)/M))):=
   fun u hu=>by
    have hp:0<1-Real.exp (-((u-3*A)/M)):=
     zH.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (k0 (by linarith) C)))
    linarith [mul_pos (zH.mpr B) hp]
  dsimp[i];split_ifs with aD aC am aV aC am aC am
  · nlinarith [exp_lt_exp.mpr (neg_lt_neg a3)]
  · refine(h1 s aD).trans_lt ?_
    have hp:0<(c-j)*((t-A)/(2*A)):=mul_pos (by linarith) (k0 (by linarith) (by linarith));linarith
  · exact((h1 s aD).trans Z.2.1.le).trans_lt (h3 t (qH am))
  · linarith
  · have:(s-A)/(2*A)<(t-A)/(2*A):=vz (by linarith) (by linarith);nlinarith [Z.2.1]
  · exact(S s (by linarith) aV).2.trans_lt (h3 t (qH am))
  · linarith
  · linarith
  · have:Real.exp (-((t-3*A)/M))<Real.exp (-((s-3*A)/M)):=
     exp_lt_exp.mpr (neg_lt_neg (vz (by linarith) C))
    nlinarith
 have I : ∀t:qa,0≤t→0 ≤ i t∧i t<1:=fun t ht=>by
  have h0:i 0=0:=by dsimp[i];rw[qO a2.le];simp
  have aI:0 ≤ i t:=by
   rcases q3 ht with rfl|hp
   · rw[h0]
   · exact h0▸(n 0 t (qE 0) hp).le
  refine⟨aI,?_⟩
  dsimp[i];split_ifs with h1 S
  · have:c*(1-Real.exp (-t))≤c:=zr H.le (by linarith [v9 (-t)]);linarith
  · have:(c-j)*((t-A)/(2*A))≤c-j:=zr (by linarith) ((zW (by linarith)).mpr (by linarith));linarith
  · have:(1-c)*(1-Real.exp (-((t-3*A)/M)))<1-c:=mul_lt_of_lt_one_right (zH.mpr B)
     (by linarith [v9 (-((t-3*A)/M))])
    linarith
 have V:Continuous i:=by
  have aA:Continuous (fun t:qa=>c*(1-Real.exp (-t))):=
   qe.mul (qe.sub (Real.continuous_exp.comp continuous_neg))
  have aB:Continuous (fun t:qa=>j+(c-j)*((t-A)/(2*A))):=qe.add (qe.mul ((zP.sub qe).div_const _))
  have ay:Continuous (fun t:qa=> c+(1-c)*(1-Real.exp (-((t-3*A)/M)))):=qe.add (qe.mul (qe.sub
   (Real.continuous_exp.comp (((zP.sub qe).div_const _).neg))))
  have aN:Continuous (fun t:qa=>if t≤3*A then j+(c-j)*((t-A)/(2*A))
   else c+(1-c)*(1-Real.exp (-((t-3*A)/M)))):=
   kO aB ay zP qe fun t ht=>by
    rw[ht,show (3*A-A)/(2*A)=1 by field_simp;ring];simp
  exact kO aA aN zP qe fun t ht=>by
   rw[ht,qO (by linarith:A≤3*A)];simp[j]
 have W : ∀y:qa,0≤y→y<1 → ∃t:qa,0≤t∧i t=y:=fun y aM b1=>by
  let T:=3*A+M*max 1 (-Real.log ((1-y)/(1-c)));have b2:3*A<T:=by
   have aR:(0:qa)<max 1 (-Real.log ((1-y)/(1-c))):=lt_of_lt_of_le vt (qp _ _)
   dsimp[T];linarith [mul_pos C aR]
  have av:y ≤ i T:=by
   dsimp[i];rw[zL (by linarith),zL (by linarith)]
   have G:(T-3*A)/M=max 1 (-Real.log ((1-y)/(1-c))):=by
    dsimp[T];rw[zG,mul_div_cancel_left₀ _ C.ne']
   rw[G];have aL:Real.exp (-max 1 (-Real.log ((1-y)/(1-c))))≤(1-y)/(1-c):=by
    have:=jo.mpr (show -max 1 (-Real.log ((1-y)/(1-c)))≤Real.log ((1-y)/(1-c)) by
     linarith [zT 1 (-Real.log ((1-y)/(1-c)))])
    rwa[Real.exp_log (k0 (by linarith) (zH.mpr B))] at this
   have:=(le_div_iff₀ (zH.mpr B)).mp aL;nlinarith
  obtain⟨t,ht,ax⟩:=zw (by linarith:0≤T) V.continuousOn
   ⟨by dsimp[i];rw[qO a2.le];simpa using aM,av⟩
  exact⟨t,ht.1,ax⟩
 let l (x:vi):qI:=if x = ⊤ then i1 else ⟨i x.toReal,(I x.toReal zh).1,(I x.toReal zh).2.le⟩
 have ab:zV l:=fun a b aj=>by
  change (l a).1<(l b).1;have ha:a ≠ ⊤ := ne_top_of_lt aj;by_cases hb:b = ⊤
  · simp only[l,ha,hb,↓reduceIte,i1];exact(I a.toReal zh).2
  · simp only[l,ha,hb,↓reduceIte]
    exact n a.toReal b.toReal zh ((ENNReal.toReal_lt_toReal ha hb).mpr aj)
 have ad:kT l:=fun u=>by
  by_cases ao:u.1=1
  · exact⟨⊤,qb (by simp[l,ao,i1])⟩
  · obtain⟨t,ht,ax⟩:=W u.1 u.2.1 (qy u.2.2 ao)
    exact⟨ENNReal.ofReal t,qb (by
     simp[l,ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht,ax])⟩
 let g:vi≃ₜqI:=(StrictMono.orderIsoOfSurjective l ab ad).toHomeomorph
 have Y : ∀z:vi,g z=l z:=fun _=>rfl;have K : ∀t:qa,0≤t→(g (ENNReal.ofReal t)).1=i t:=fun t ht=>by
  rw[Y];simp[l,ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht]
 have E:g ⊤ = i1:=by rw[Y];simp[l]
 obtain⟨a7,_,ae⟩:=vN;let χ:=qB.symm.trans g;let m':=qk (a7.trans χ) za
 have af : ∀x y:qI,m' (x,y)=g (g.symm x+g.symm y):=fun x y=>by
  have:m'=qk χ x2:=by
   dsimp[m'];rw[←ae];ext p;simp[qk,Homeomorph.trans_apply]
  rw[this];simp[qk,χ,x2]
 have ac:({0,c,1} : Set qa)⊆qd (0:qa) 1:=by
  rintro r (rfl|rfl|rfl)
  · exact⟨qE 0,qx⟩
  · exact⟨H.le,B.le⟩
  · exact⟨qx,qE 1⟩
 have Q:zI ({0,c,1} : Set qa):=xT.union (xT.union xT)
 have a6 : ∀r∈vF (0:qa) c,r∉({0,c,1} : Set qa):=by
  rintro r ⟨h1,S⟩ (rfl|rfl|rfl)<;>linarith
 have ap : ∀r∈vF c 1,r∉({0,c,1} : Set qa):=by
  rintro r ⟨h1,S⟩ (rfl|rfl|rfl)<;>linarith
 have o : ∀u d:qa,0≤u→0≤d →
  0≤Real.exp (-u)-Real.exp (-(u+d))∧Real.exp (-u)-Real.exp (-(u+d))≤d:=by
  intro u d hu hd;refine⟨zo.mpr (jo.mpr (by linarith)),?_⟩
  have h1:1-Real.exp (-d)≤d:=by linarith [add_one_le_exp (-d)]
  have S:Real.exp (-u)≤1:=jP.mpr (by linarith)
  have U:Real.exp (-u)-Real.exp (-(u+d))=Real.exp (-u)*(1-Real.exp (-d)):=by
   rw[neg_add,Real.exp_add];ring
  rw[U];exact(zE (zo.mpr (jP.mpr
   (by linarith))) S).trans h1
 refine⟨m',⟨a7.trans χ,rfl⟩,jE ((zc (by linarith:0≤2*J)).mpr fun⟨x,y⟩=> ?_)
  (by linarith [qR (c/2) (ε/4)])⟩
 change |(zX c (x,y)).1-(m' (x,y)).1| ≤ 2*J;rw[abs_sub_comm,af]
 by_cases a5:g.symm x = ⊤ ∨ g.symm y = ⊤
 · have ac:({0,c,1} : Set qa)⊆qd 0 1:=by
    rintro r (rfl|rfl|rfl)
    · exact⟨qE 0,qx⟩
    · exact⟨H.le,B.le⟩
    · exact⟨qx,qE 1⟩
   have aa:=vv ac Q (by simp) (by simp) (fun _=>false);rcases a5 with hx|hy
   · have aY:x=i1:=by rw[←g.apply_symm_apply x,hx,E]
     have S:(zX c (x,y)).1=1:=aY▸qq qn (aa.2.2.1 y).1
     rw[hx,top_add,E,S];change |(1:qa)-1| ≤ _;rw[xP,x5];linarith
   · have aW:y=i1:=by rw[←g.apply_symm_apply y,hy,E]
     have S:(zX c (x,y)).1=1:=aW▸qq qn (aa.2.2.1 x).2
     rw[hy,add_top,E,S];change |(1:qa)-1| ≤ _;rw[xP,x5];linarith
 · have X:g.symm x ≠ ⊤ := fun h=>a5 (zA h)
   have a0:g.symm y ≠ ⊤ := fun h=>a5 (z1 h);let s:=(g.symm x).toReal;let t:=(g.symm y).toReal
   have O:0≤s:=zh;have N:0≤t:=zh;have L:x.1=i s:=by
    exact(qq qn (g.apply_symm_apply x)).symm.trans (by rw[←ENNReal.ofReal_toReal X];exact K s O)
   have P:y.1=i t:=by
    exact(qq qn (g.apply_symm_apply y)).symm.trans (by rw[←ENNReal.ofReal_toReal a0];exact K t N)
   have aE:(g (g.symm x+g.symm y)).1=i (s+t):=by
    rw[←ENNReal.ofReal_toReal X,←ENNReal.ofReal_toReal a0,←ENNReal.ofReal_add O N,K _ (vy O N)]
   rw[aE];have k:i (3*A)=c:=by
    dsimp[i];rw[zL (by linarith),qO (qE _),
     show (3*A-A)/(2*A)=1 by field_simp;ring];ring
   have F:i A=j:=by dsimp[i];rw[qO (qE _)]
   have f : ∀a b:qa,0≤a → a≤b→i a ≤ i b:=fun a b ha aj=>by
    rcases q3 aj with rfl|aO
    · exact qE _
    · exact(n a b ha aO).le
   have ah : ∀a b:qa,0≤a → a≤c→0≤b→b≤c →
    qQ {0,c,1} (fun _=>false) a b=a+b-a*b/c:=fun a b aP au aJ aw=>by
    rw[zB Q (by simp) (by simp) _ (by simp) (by simp)
     (qE 0) B.le H a6 ⟨aP,au⟩ ⟨aJ,aw⟩]
    dsimp[z0];ring
   have ai : ∀a b:qa,c≤a → a≤1 → c≤b→b≤1 →qQ {0,c,1} (fun _=>false) a b =
    c+(a-c)+(b-c)-(a-c)*(b-c)/(1-c):=fun a b au aX aw aS=>by
    rw[zB Q (by simp) (by simp) _ (by simp) (by simp)
     H.le (qE 1) B ap ⟨au,aX⟩ ⟨aw,aS⟩]
    dsimp[z0]
   have a9:(zX c (x,y)).1=qQ ({0,c,1} : Set qa) (fun _=>false) x.1 y.1:=rfl;rw[a9]
   by_cases a8:s≤3*A<;>by_cases a4:t≤3*A
   · have w:x.1≤c:=L▸k▸f s (3*A) O a8
     have q:y.1≤c:=P▸k▸f t (3*A) N a4;by_cases D:s≤A∧t≤A
     · have R:qQ {0,c,1} (fun _=>false) x.1 y.1 =
        c*(1-Real.exp (-(s+t))):=by
        rw[ah x.1 y.1 x.2.1 w y.2.1 q,L,P];dsimp[i];rw[qO D.1,qO D.2,neg_add,Real.exp_add]
        field_simp;ring
       rw[R];rcases qv (s+t) A with a3|a3
       · dsimp[i];rw[qO a3,xP,x5];linarith
       · have h1:j ≤ i (s+t)∧i (s+t)≤c:=⟨F▸f A (s+t) a2.le a3,
          k▸f (s+t) (3*A) (vy O N) (by linarith)⟩
         have S:j≤c*(1-Real.exp (-(s+t)))∧c*(1-Real.exp (-(s+t)))≤c:=
          ⟨by dsimp[j];nlinarith [jo.mpr (neg_le_neg a3)],
              zr H.le (by linarith [v9 (-(s+t))])⟩
         rw[jq];constructor<;>linarith [Z.1]
     · have az:A≤s+t:=by
        by_cases ag:s≤A
        · have:A<t:=qH fun an=>D ⟨ag,an⟩;linarith
        · linarith
       have al:j≤max x.1 y.1:=by
        by_cases ag:s≤A
        · have an:A≤t:=(qH fun h=>D ⟨ag,h⟩).le;exact(F▸P▸f A t a2.le an).trans (zT _ _)
        · exact(F▸L▸f A s a2.le (v8 ag)).trans (qp _ _)
       have aF:j≤qQ {0,c,1} (fun _=>false) x.1 y.1 ∧qQ {0,c,1} (fun _=>false) x.1 y.1≤c:=
        ⟨al.trans (vb Q (by simp) (by simp) _ x.2 y.2).1,by
         rw[zB Q (by simp) (by simp) _ (by simp) (by simp)
          (qE 0) B.le H a6 ⟨x.2.1,w⟩ ⟨y.2.1,q⟩]
         exact(x6 _ H ⟨x.2.1,w⟩ ⟨y.2.1,q⟩).2⟩
       have aq:i (6*A)≤c+J:=by
        dsimp[i];rw[zL (by linarith),zL (by linarith),
         show (6*A-3*A)/M=3*A/M by ring,a1]
        have h1:=(o 0 J (qE 0) ak.le).2;simp only[neg_zero,Real.exp_zero,zero_add] at h1
        have S:(1-c)*(1-Real.exp (-J))≤1-Real.exp (-J):=zE (zo.mpr (jP.mpr (by linarith)))
         (by linarith)
        linarith
       have aH:j ≤ i (s+t)∧i (s+t)≤c+J:=⟨F▸f A (s+t) a2.le az,
        (f (s+t) (6*A) (vy O N) (by linarith)).trans aq⟩
       rw[jq];constructor<;>linarith [Z.1]
   · have w:x.1≤c:=L▸k▸f s (3*A) O a8
     have q:c≤y.1:=P▸k▸f (3*A) t (by linarith) (v8 a4)
     have R:qQ {0,c,1} (fun _=>false) x.1 y.1=y.1:=by
      dsimp[qQ];rw[qO ⟨c,by simp,by rw[qo (w.trans q)];exact w,
       by rw[qf (w.trans q)];exact q⟩,qf (w.trans q)]
     rw[R,P];have aZ:3*A<t:=qH a4;dsimp[i]
     rw[zL (by linarith),zL (by linarith),zL (by linarith),zL (by linarith)]
     let u:=(t-3*A)/M;let d:=s/M
     have G:(s+t-3*A)/M=u+d:=by dsimp[u,d];ring
     rw[G];have hl:=o u d (qV (by linarith) C.le) (qV O C.le);have ar:d≤J:=(zf a8 C.le).trans a1.le
     have U:(c+(1-c)*(1-Real.exp (-(u+d)))) - (c+(1-c)*(1-Real.exp (-u))) =
      (1-c)*(Real.exp (-u)-Real.exp (-(u+d))):=by ring
     rw[U,zi (zk (zH.mpr B).le hl.1)]
     calc (1-c)*(Real.exp (-u)-Real.exp (-(u+d)))
         ≤ Real.exp (-u)-Real.exp (-(u+d)):=zE hl.1 (by linarith)
       _≤d:=hl.2
       _≤2*J:=by linarith
   · have w:c≤x.1:=L▸k▸f (3*A) s (by linarith) (v8 a8)
     have q:y.1≤c:=P▸k▸f t (3*A) N a4;have R:qQ {0,c,1} (fun _=>false) x.1 y.1=x.1:=by
      dsimp[qQ];rw[qO ⟨c,by simp,by rw[qh (q.trans w)];exact q,
       by rw[qm (q.trans w)];exact w⟩,qm (q.trans w)]
     rw[R,L];dsimp[i];rw[zL (by linarith),zL (by linarith),zL (by linarith),zL (by linarith)]
     let u:=(s-3*A)/M;let d:=t/M
     have G:(s+t-3*A)/M=u+d:=by dsimp[u,d];ring
     rw[G];have hl:=o u d (qV (by linarith) C.le) (qV N C.le);have ar:d≤J:=(zf a4 C.le).trans a1.le
     have U:(c+(1-c)*(1-Real.exp (-(u+d)))) - (c+(1-c)*(1-Real.exp (-u))) =
      (1-c)*(Real.exp (-u)-Real.exp (-(u+d))):=by ring
     rw[U,zi (zk (zH.mpr B).le hl.1)];exact(zE hl.1 (by linarith)).trans (hl.2.trans (by linarith))
   · have w:c≤x.1:=L▸k▸f (3*A) s (by linarith) (v8 a8)
     have q:c≤y.1:=P▸k▸f (3*A) t (by linarith) (v8 a4);let u:=(s-3*A)/M;let v:=(t-3*A)/M
     have aQ:0≤u:=qV (by linarith) C.le;have aU:0≤v:=qV (by linarith) C.le
     have aK:x.1=c+(1-c)*(1-Real.exp (-u)):=by
      rw[L];dsimp[i];rw[zL (by linarith),zL (by linarith)]
     have aG:y.1=c+(1-c)*(1-Real.exp (-v)):=by
      rw[P];dsimp[i];rw[zL (by linarith),zL (by linarith)]
     have R:qQ {0,c,1} (fun _=>false) x.1 y.1 =
      c+(1-c)*(1-Real.exp (-(u+v))):=by
      rw[ai x.1 y.1 w x.2.2 q y.2.2,aK,aG,neg_add,Real.exp_add]
      have:1-c≠0:=(zH.mpr B).ne';field_simp;ring
     rw[R];dsimp[i];rw[zL (by linarith),zL (by linarith)];have G:(s+t-3*A)/M=(u+v)+J:=by
      rw[←a1];dsimp[u,v];ring
     rw[G];have hl:=o (u+v) J (vy aQ aU) ak.le
     have U:(c+(1-c)*(1-Real.exp (-((u+v)+J)))) - (c+(1-c)*(1-Real.exp (-(u+v)))) =
      (1-c)*(Real.exp (-(u+v))-Real.exp (-((u+v)+J))):=by ring
     rw[U,zi (zk (zH.mpr B).le hl.1)];exact(zE hl.1 (by linarith)).trans (hl.2.trans (by linarith))
private theorem xo {f d c g : qa} (φ : qd f d ≃ₜ qd c g) : Continuous (qk φ) := by
 rw[zF];intro i;rw[ContinuousAt,q7];intro j a
 obtain⟨k,h,b⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous φ.continuous) (j/2) (x4 a)
 refine vc.mpr ⟨k,h,fun m hm=> jE ((zc (x4 a).le).mpr fun p=> (b ((qT _).trans_lt hm)).le) (kQ a)⟩
private noncomputable def vZ {c : qa} (l : 0 < c) (m : c < 1) (b a : zY 0 1)
    (g : qA b i1) (f : qK a i0) : zY 0 1 where
  toFun p :=
    let v := if p.1.1 ≤ c ∧ p.2.1 ≤ c then
        c * (b (qg (p.1.1 / c), qg (p.2.1 / c))).1
      else if c ≤ p.1.1 ∧ c ≤ p.2.1 then
        c + (1 - c) * (a (qg ((p.1.1 - c) / (1 - c)),
                           qg ((p.2.1 - c) / (1 - c)))).1
      else max p.1.1 p.2.1
    ⟨v, by
      dsimp [v]; split_ifs
      · exact zk l.le (b _).2.1
      · exact vy l.le (zk (zH.mpr m).le (a _).2.1)
      · exact z4 p.1.2.1,
     by
      dsimp [v]; split_ifs
      · exact (zr l.le (b _).2.2).trans m.le
      · have B : (1 - c) * (a (qg ((p.1.1 - c) / (1 - c)),
            qg ((p.2.1 - c) / (1 - c)))).1 ≤ 1 - c :=
          zr (zH.mpr m).le (a _).2.2
        linarith
      · exact q4 p.1.2.2 p.2.2.2⟩
  continuous_toFun := by
    have i : Continuous (fun p : qI × qI => p.1.1) :=
      qc.comp qD
    have j : Continuous (fun p : qI × qI => p.2.1) :=
      qc.comp qz
    have u : Continuous (fun p : qI × qI =>
        c * (b (qg (p.1.1 / c), qg (p.2.1 / c))).1) :=
      qe.mul (qc.comp (b.continuous.comp
        ((qU.comp (i.div_const c)).prodMk
         (qU.comp (j.div_const c)))))
    have A : Continuous (fun p : qI × qI =>
        c + (1 - c) * (a (qg ((p.1.1 - c) / (1 - c)),
                           qg ((p.2.1 - c) / (1 - c)))).1) :=
      qe.add (qe.mul (qc.comp
        (a.continuous.comp
          ((qU.comp ((i.sub qe).div_const _)).prodMk
           (qU.comp ((j.sub qe).div_const _))))))
    have y := i.max j
    have d : 0 < 1 - c := zH.mpr m
    have k : qg 0 = i0 := qb (by simp [qg, i0])
    have q : qg 1 = i1 := qb (by simp [qg, i1])
    have x : Continuous (fun p : qI × qI =>
        if c ≤ p.1.1 ∧ c ≤ p.2.1 then
          c + (1 - c) * (a (qg ((p.1.1 - c) / (1 - c)),
                             qg ((p.2.1 - c) / (1 - c)))).1
        else max p.1.1 p.2.1) := by
      have : ∀ p : qI × qI, (c ≤ p.1.1 ∧ c ≤ p.2.1) ↔ c ≤ min p.1.1 p.2.1 :=
        fun _ => le_min_iff.symm
      simp_rw [this]
      refine kO A y qe (i.min j) fun p hp => ?_
      rcases min_choice p.1.1 p.2.1 with r | s
      · have o : p.1.1 = c := r.symm.trans hp.symm
        have n : c ≤ p.2.1 := hp.trans_le (qR _ _)
        have w : (p.2.1 - c) / (1 - c) ∈ qd (0 : qa) 1 :=
          ⟨qV (zo.mpr n) d.le, (zW d).mpr (by linarith [p.2.2.2])⟩
        rw [o, xP, zero_div, k, (f.2 _).1, qr w]
        dsimp; rw [mul_div_cancel₀ _ d.ne', xK, qf n]
      · have n : p.2.1 = c := s.symm.trans hp.symm
        have o : c ≤ p.1.1 := hp.trans_le (ql _ _)
        have w : (p.1.1 - c) / (1 - c) ∈ qd (0 : qa) 1 :=
          ⟨qV (zo.mpr o) d.le, (zW d).mpr (by linarith [p.1.2.2])⟩
        rw [n, xP, zero_div, k, (f.2 _).2, qr w]
        dsimp; rw [mul_div_cancel₀ _ d.ne', xK, qm o]
    refine qi ?_ _
    have : ∀ p : qI × qI, (p.1.1 ≤ c ∧ p.2.1 ≤ c) ↔ max p.1.1 p.2.1 ≤ c :=
      fun _ => max_le_iff.symm
    simp_rw [this]
    refine kO u x (i.max j) qe fun p hp => ?_
    have t : c * (b (qg (p.1.1 / c), qg (p.2.1 / c))).1 = c := by
      rcases max_choice p.1.1 p.2.1 with r | s
      · rw [r.symm.trans hp, kH l.ne', q, (g _).1]; change c * 1 = c; ring
      · rw [s.symm.trans hp, kH l.ne', q, (g _).2]; change c * 1 = c; ring
    rw [t]; split_ifs with h
    · have r : p.1.1 = c := qZ ((qp _ _).trans hp.le) h.1
      have s : p.2.1 = c := qZ ((zT _ _).trans hp.le) h.2
      rw [r, s, xP, zero_div, k, (f.2 i0).1]; change c = c + (1 - c) * 0; ring
    · exact hp.symm
private def zm (a : zY 0 1) : Set (zY 0 1) :=
 {m:zY 0 1 | ∃φ:qI≃ₜqI,φ i0=i0∧qk φ a=m}
private theorem xb {φ : qI ≃ₜ qI} (i : φ i0 = i0) : φ i1 = i1 := by
 by_contra c
 obtain⟨u,hu⟩ : ∃u,φ u=i1:=⟨φ.symm i1,φ.apply_symm_apply i1⟩;have g:0<u.1:=qy u.2.1 fun h=>by
  have:u=i0:=qb h.symm;rw[this,i] at hu;exact zero_ne_one (qq qn hu)
 have f:u.1<1:=qy u.2.2 fun h=>by
  have:u=i1:=qb h;exact c (this▸hu)
 exact(z7 (qc.comp (φ.continuous.comp qU)).continuousOn
  (fun a ha b hb d=>qq qn (φ.injective (qb (by
   simpa[qr ha,qr hb] using d))))
  (fun a _=>(φ _).2) g f).2 (by simp[zu u,hu,i1])
private theorem kA {φ : qI ≃ₜ qI} (i : φ i0 = i0) {a m : zY 0 1}
 (g : m ∈ zJ (zm a)) : qk φ m ∈ zJ (zm a) := by
 rw[zb];intro h b;obtain⟨j,d,c⟩:=vR.mp ((xo φ).continuousAt (x:=m)) h b
 obtain⟨w,⟨f,hψ0,rfl⟩,hdw⟩:=zb.mp g j d
 refine⟨qk φ (qk f a),⟨f.trans φ,by simp[hψ0,i],by
  ext p;simp[qk,Homeomorph.trans_apply]⟩,?_⟩
 rw[j2];exact c (by rwa[j2])
private theorem kh {c : qa} (j : 0 < c) (m : c < 1) {A t : zY 0 1} (B : qA A i1) (E : qK t i0)
 (h1 : A ∈ zJ (zm za)) (h2 : t ∈ zJ (zm za)) : vZ j m A t B E ∈ zJ (zm za) := by
 rw[zb];intro ε U;obtain⟨aB,⟨i,hφ₁0,rfl⟩,a6⟩:=zb.mp h1 (ε/2) (x4 U)
 obtain⟨aC,⟨d,hφ₂0,rfl⟩,aa⟩:=zb.mp h2 (ε/2) (x4 U);have l:=xb hφ₁0;have H:=xb hφ₂0;have Z:=zR hφ₁0 l
 have P:=zR hφ₂0 H;have o:qA (qk i za) i1:=l▸zj i xf;have q:qK (qk d za) i0:=hφ₂0▸qG d xn
 have k:0<1-c:=zH.mpr m
 let f (u:qI):qI:=if u.1≤c then
  ⟨c*(i (qg (u.1/c))).1,zk j.le (i _).2.1,(zr j.le (i _).2.2).trans m.le⟩
  else
   ⟨c+(1-c)*(d (qg ((u.1-c)/(1-c)))).1,vy j.le (zk k.le (d _).2.1),
    by have:(1-c)*(d (qg ((u.1-c)/(1-c)))).1≤1-c:=zr k.le (d _).2.2;linarith⟩
 have S:qg 0=i0:=qb (by simp[qg,i0]);have M:qg 1=i1:=qb (by simp[qg,i1]);have aw:Continuous f:=by
  have aj : ∀u:qI,(f u).1 =if u.1≤c then c*(i (qg (u.1/c))).1
   else c+(1-c)*(d (qg ((u.1-c)/(1-c)))).1:=fun u=>by
   dsimp[f];split_ifs<;>rfl
  refine qi (Continuous.congr (kO (qe.mul (qc.comp (i.continuous.comp
   (qU.comp (qc.div_const c)))))
   (qe.add (qe.mul (qc.comp (d.continuous.comp (qU.comp ((qc.sub qe).div_const _))))))
   qc qe fun u hu=>by
    change c*(i (qg (u.1/c))).1=c+(1-c)*(d (qg ((u.1-c)/(1-c)))).1
    rw[hu,kH j.ne',M,l,xP,zero_div,S,hφ₂0]
    change c*1=c+(1-c)*0;ring) fun u=>(aj u).symm) _
 have K:zV (fun u:qI=>(f u).1):=fun s n hu=>by
  have a9:s.1<n.1:=qF.mpr hu;dsimp[f];split_ifs with h1 h2 h2
  · refine kk (Z (qF.mp ?_)) j
    rw[qr ⟨qV s.2.1 j.le,(zW j).mpr h1⟩,qr ⟨qV n.2.1 j.le,(zW j).mpr h2⟩];exact vz a9 j
  · have aE:c*(i (qg (s.1/c))).1≤c:=zr j.le (i _).2.2
    have ag:0<(d (qg ((n.1-c)/(1-c)))).1:=by
     have aF:(d i0).1=0:=qq qn hφ₂0
     have ah:i0<qg ((n.1-c)/(1-c)):=qF.mp (by
      rw[qr ⟨qV (by linarith) k.le,
       (zW k).mpr (by linarith [n.2.2])⟩]
      exact k0 (by linarith) k)
     linarith [P ah]
    linarith [mul_pos k ag]
  · linarith
  · have ae:qg ((s.1-c)/(1-c))<qg ((n.1-c)/(1-c)):=qF.mp (by
     rw[qr ⟨qV (by linarith) k.le,(zW k).mpr (by linarith [s.2.2])⟩,
      qr ⟨qV (by linarith) k.le,(zW k).mpr (by linarith [n.2.2])⟩]
     exact vz (by linarith) k)
    have a5:(d (qg ((s.1-c)/(1-c)))).1<(d (qg ((n.1-c)/(1-c)))).1:=P ae
    change c+_<c+_;linarith [kk a5 k]
 have ai:f i0=i0:=qb (by
  change (if i0.1≤c then _ else _:qI).1=0;rw[qO (by change (0:qa)≤c;exact j.le)]
  change c*(i (qg (0/c))).1=0;rw[zero_div,S,hφ₁0];change c*0=0;ring)
 have az:f i1=i1:=qb (by
  change (if i1.1≤c then _ else _:qI).1=1;rw[zL (by change ¬(1:qa)≤c;linarith)]
  change c+(1-c)*(d (qg ((1-c)/(1-c)))).1=1
  rw[kH k.ne',M,H];change c+(1-c)*1=1;ring)
 let R:=v6 f aw K ai az;have an : ∀u,R u=f u:=fun _=>rfl
 have Q:vZ j m (qk i za) (qk d za) o q =
  qk R (zX c):=by
  have X:zI ({0,c,1} : Set qa):=xT.union (xT.union xT)
  have a4 : ∀r∈vF (0:qa) c,r∉({0,c,1} : Set qa):=by
   rintro r ⟨r1,r2⟩ (rfl|rfl|rfl)<;>linarith
  have a3 : ∀r∈vF c 1,r∉({0,c,1} : Set qa):=by
   rintro r ⟨r1,r2⟩ (rfl|rfl|rfl)<;>linarith
  have Y:(f ⟨c,j.le,m.le⟩).1=c:=by
   dsimp[f];rw[qO (qE c),kH j.ne',M,l];change c*1=c;ring
  have F : ∀u:qI,(f u).1≤c↔u.1≤c:=fun u=> ⟨fun h=>q9 fun av=>h.not_gt (Y▸K (qF.mp av)),
   fun h=>Y▸K.monotone (qP.mp h)⟩
  have I : ∀u:qI,c≤(f u).1↔c≤u.1:=fun u=> ⟨fun h=>q9 fun a9=>h.not_gt (Y▸K (qF.mp a9)),
   fun h=>Y▸K.monotone (qP.mp h)⟩
  have L : ∀u:qI,c≤u.1 →
   (f u).1=c+(1-c)*(d (qg ((u.1-c)/(1-c)))).1:=fun u hu=>by
   dsimp[f];split_ifs with h
   · have ar:u.1=c:=qZ h hu
     rw[ar,kH j.ne',M,l,xP,zero_div,S,hφ₂0];change c*1=c+(1-c)*0;ring
   · rfl
  ext⟨x,y⟩
  obtain⟨u,rfl⟩ : ∃u,R u=x:=⟨R.symm x,R.apply_symm_apply x⟩
  obtain⟨v,rfl⟩ : ∃v,R v=y:=⟨R.symm y,R.apply_symm_apply y⟩
  have hR:(qk R (zX c) (R u,R v)).1 =
   (f (zX c (u,v))).1:=by
   simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];rfl
  rw[hR,an u,an v]
  change (if (f u).1≤c∧(f v).1≤c then _ else if c≤(f u).1∧c≤(f v).1 then _ else _)=_
  simp only[F u,F v,I u,I v];split_ifs with C G
  · have a2:qg ((f u).1/c)=i (qg (u.1/c)):=by
     dsimp[f];rw[qO C.1,mul_div_cancel_left₀ _ j.ne',zu]
    have a8:qg ((f v).1/c)=i (qg (v.1/c)):=by
     dsimp[f];rw[qO C.2,mul_div_cancel_left₀ _ j.ne',zu]
    rw[a2,a8];dsimp only[qk,ContinuousMap.coe_mk];rw[i.symm_apply_apply,i.symm_apply_apply]
    have D:(zX c (u,v)).1=u.1+v.1-u.1*v.1/c:=by
     change qQ {0,c,1} (fun _=>false) u.1 v.1=_
     rw[zB X (by simp) (by simp) _ (by simp) (by simp)
      (qE 0) m.le j a4 ⟨u.2.1,C.1⟩ ⟨v.2.1,C.2⟩]
     dsimp[z0];ring
    have N:(zX c (u,v)).1≤c:=by
     rw[D];have:c-(u.1+v.1-u.1*v.1/c)=(c-u.1)*(c-v.1)/c:=by
      field_simp;ring
     have aD:0≤(c-u.1)*(c-v.1)/c:=qV (zk (by linarith [C.1]) (by linarith [C.2])) j.le;linarith
    change _=(f (zX c (u,v))).1;dsimp[f];rw[qO N];congr 2
    apply qb
    congr 1;congr 1;apply qb
    change (qg (u.1/c)).1+(qg (v.1/c)).1-(qg (u.1/c)).1*(qg (v.1/c)).1 =(qg ((zX c (u,v)).1/c)).1
    have T:(qg ((zX c (u,v)).1/c)).1=(zX c (u,v)).1/c:=
     qq qn (qr ⟨qV (zX c (u,v)).2.1 j.le,(zW j).mpr N⟩)
    rw[qr ⟨qV u.2.1 j.le,(zW j).mpr C.1⟩,qr ⟨qV v.2.1 j.le,(zW j).mpr C.2⟩,T,D];field_simp
  · have a2:qg (((f u).1-c)/(1-c))=d (qg ((u.1-c)/(1-c))):=by
     rw[L u G.1,zG,mul_div_cancel_left₀ _ k.ne',zu]
    have a8:qg (((f v).1-c)/(1-c))=d (qg ((v.1-c)/(1-c))):=by
     rw[L v G.2,zG,mul_div_cancel_left₀ _ k.ne',zu]
    rw[a2,a8];dsimp only[qk,ContinuousMap.coe_mk];rw[d.symm_apply_apply,d.symm_apply_apply]
    have D:(zX c (u,v)).1 =
     c+(u.1-c)+(v.1-c)-(u.1-c)*(v.1-c)/(1-c):=by
     change qQ {0,c,1} (fun _=>false) u.1 v.1=_
     rw[zB X (by simp) (by simp) _ (by simp) (by simp)
      j.le (qE 1) m a3 ⟨G.1,u.2.2⟩ ⟨G.2,v.2.2⟩]
     dsimp[z0]
    have O:c≤(zX c (u,v)).1:=
     G.1.trans ((qp _ _).trans (vb X (zA rfl) (z1 (z1 rfl)) (fun _=>false) u.2 v.2).1)
    change c+(1-c)*(d (za (qg ((u.1-c)/(1-c)),qg ((v.1-c)/(1-c))))).1 =(f (zX c (u,v))).1
    rw[L _ O];congr 1;congr 1;congr 1;congr 1;apply qb
    have ak:(za (qg ((u.1-c)/(1-c)),qg ((v.1-c)/(1-c)))).1 =(u.1-c)/(1-c)+(v.1-c)/(1-c) -
     (u.1-c)/(1-c)*((v.1-c)/(1-c)):=by
     change (qg ((u.1-c)/(1-c))).1+(qg ((v.1-c)/(1-c))).1 -
      (qg ((u.1-c)/(1-c))).1*(qg ((v.1-c)/(1-c))).1=_
     rw[qr ⟨qV (by linarith [G.1]) k.le,(zW k).mpr (by linarith [u.2.2])⟩,
      qr ⟨qV (by linarith [G.2]) k.le,(zW k).mpr (by linarith [v.2.2])⟩]
    have T:(qg (((zX c (u,v)).1-c)/(1-c))).1 =((zX c (u,v)).1-c)/(1-c):=
     qq qn (qr ⟨qV (zo.mpr O) k.le,(zW k).mpr (kP (zX c (u,v)).2.2 c)⟩)
    rw[ak,T,D];field_simp;ring
  · have af:min u.1 v.1≤c∧c≤max u.1 v.1:=by
     rcases qv u.1 c with hu|hu
     · have hv:c≤v.1:=q9 fun hv=>C ⟨hu,hv.le⟩;exact⟨qu hu,k3 hv⟩
     · have hv:v.1≤c:=q9 fun hv=>G ⟨hu,hv.le⟩;exact⟨qX hv,z4 hu⟩
    have D:zX c (u,v) =⟨max u.1 v.1,z4 u.2.1,q4 u.2.2 v.2.2⟩:=qb (by
     change qQ ({0,c,1} : Set qa) (fun _=>false) u.1 v.1=max u.1 v.1
     dsimp[qQ];rw[qO ⟨c,by simp,af⟩])
    rw[D];rcases qv u.1 v.1 with al|am
    · have:(⟨max u.1 v.1,z4 u.2.1,q4 u.2.2 v.2.2⟩:qI)=v:=qb (qf al)
      rw[this,qf (K.monotone (qP.mp al))]
    · have:(⟨max u.1 v.1,z4 u.2.1,q4 u.2.2 v.2.2⟩:qI)=u:=qb (qm am)
      rw[this,qm (K.monotone (qP.mp am))]
 have a1:dist (vZ j m A t B E) (vZ j m (qk i za) (qk d za) o q) ≤ ε/2:=
  (zc (x4 U).le).mpr fun p=>by
   dsimp[vZ];split_ifs
   · have a7 : ∀a b:qa,c*a-c*b=c*(a-b):=fun _ _=>by ring
     change |c*_-c*_| ≤ _;rw[a7,abs_mul,jl j]
     exact(zE (xU _) m.le).trans ((qT (f:=A) (g:=qk i za) _).trans a6.le)
   · have a7 : ∀a b:qa,(c+(1-c)*a)-(c+(1-c)*b)=(1-c)*(a-b):=
      fun _ _=>by ring
     change |(c+(1-c)*_)-(c+(1-c)*_)| ≤ _;rw[a7,abs_mul,jl k]
     exact(zE (xU _) (by linarith)).trans ((qT (f:=t) (g:=qk d za) _).trans aa.le)
   · simp[(half_pos U).le]
 have W:vZ j m (qk i za) (qk d za) o q ∈
  zJ (zm za):=by
  rw[Q];refine kA ai ?_
  have D:=j8 j m;rw[zb] at D ⊢;intro η ay
  obtain⟨w,⟨J,rfl⟩,ac⟩:=D (min (1/2) η) (vA (by norm_num) ay);have ap:J i0=i0:=by
   rcases z2 (qG J xn) with h|h
   · exact qb h
   · exfalso
     have a0:J i0=i1:=qb h;have V:J i1=i0:=by
      have:=xb (φ:=J.trans qL) (by simp[a0,xS]);exact qL.injective (by simpa[xR] using this)
     have ao:=(qT (i1,i0)).trans_lt (ac.trans_le (ql _ _));have aq:(qk J za (i1,i0)).1=0:=by
      have aA:J.symm i1=i0:=J.injective (by simp[a0]);have au:J.symm i0=i1:=J.injective (by simp[V])
      change (J (za (J.symm i1,J.symm i0))).1=0;rw[aA,au,(xn.2 i1).1,V];rfl
     have ad:({0,c,1} : Set qa)⊆qd 0 1:=by
      rintro r (rfl|rfl|rfl)
      · exact⟨qE 0,qx⟩
      · exact⟨j.le,m.le⟩
      · exact⟨qx,qE 1⟩
     have ab:=vv ad (xT.union (xT.union xT)) (zA rfl) (z1 (z1 rfl)) (fun _=>false)
     have ax:(zX c (i1,i0)).1=1:=qq qn (ab.2.2.1 i0).1
     have : |(zX c (i1,i0)).1-(qk J za (i1,i0)).1| < 1/2:=ao;rw[aq,ax] at this;norm_num at this
  exact⟨qk J za,⟨J,ap,rfl⟩,ac.trans_le (qR _ _)⟩
 obtain⟨w,hw,ac⟩:=zb.mp W (ε/2) (x4 U);refine⟨w,hw,?_⟩
 linarith [dist_triangle (vZ j m A t B E) (vZ j m (qk i za) (qk d za) o q) w]
private theorem kN {a : zY 0 1} (c : qK a i0) (b : qA a i1) :
 zm a ⊆ {m : zY 0 1 | qK m i0 ∧ qA m i1} := by
 rintro _ ⟨φ,h0,rfl⟩;exact⟨h0▸qG φ c,xb h0▸zj φ b⟩
private theorem xH : zJ (zm za) = {m : zY 0 1 | qK m i0 ∧ qA m i1} ∧
 zJ (zm xv) = {m : zY 0 1 | qK m i0 ∧ qA m i1} := by
  let ISem:={m:zY 0 1|qK m i0∧qA m i1};have L:zI ISem:=(v0 i0).inter (j9 i1)
  have aP:xv∈zJ (zm za):=by
    rw[zb];intro ε K;obtain⟨w,⟨φ,rfl⟩,a9⟩:=zb.mp kK (min (1/2) ε) (vA (by norm_num) K)
    have h0:φ i0=i0:=by
      rcases z2 (qG φ xn) with h|h
      · exact qb h
      · exfalso
        have G:φ i0=i1:=qb h
        have ad:φ i1=i0:=qL.injective (by
          simpa[xR] using xb (φ:=φ.trans qL) (by simp[G,xS]))
        have R : |(xv (i1,i0)).1-(qk φ za (i1,i0)).1| < 1/2:=
          (qT (i1,i0)).trans_lt (a9.trans_le (ql _ _))
        have aK:φ.symm i1=i0:=φ.injective (by simp[G])
        have aN:φ.symm i0=i1:=φ.injective (by simp[ad]);have hL:(xv (i1,i0)).1=1:=qq qn (v7 i0).1
        have hR:(qk φ za (i1,i0)).1=0:=by
          change (φ (za (φ.symm i1,φ.symm i0))).1=0;rw[aK,aN,(xn.2 i1).1,ad];rfl
        rw[hL,hR] at R;norm_num at R
    exact⟨qk φ za,⟨φ,h0,rfl⟩,a9.trans_le (qR _ _)⟩
  have aB:za∈zJ (zm xv):=by
    rw[zb];intro ε K;obtain⟨w,⟨φ,rfl⟩,a9⟩:=zb.mp kI (min (1/2) ε) (vA (by norm_num) K)
    have h0:φ i0=i0:=by
      rcases z2 (qG φ ji) with h|h
      · exact qb h
      · exfalso
        have G:φ i0=i1:=qb h
        have ad:φ i1=i0:=qL.injective (by
          simpa[xR] using xb (φ:=φ.trans qL) (by simp[G,xS]))
        have R : |(za (i1,i0)).1-(qk φ xv (i1,i0)).1| < 1/2:=
          (qT (i1,i0)).trans_lt (a9.trans_le (ql _ _))
        have aK:φ.symm i1=i0:=φ.injective (by simp[G])
        have aN:φ.symm i0=i1:=φ.injective (by simp[ad]);have hL:(za (i1,i0)).1=1:=qq qn (xf i0).1
        have hR:(qk φ xv (i1,i0)).1=0:=by
          change (φ (xv (φ.symm i1,φ.symm i0))).1=0;rw[aK,aN,(ji.2 i1).1,ad];rfl
        rw[hL,hR] at R;norm_num at R
    exact⟨qk φ xv,⟨φ,h0,rfl⟩,a9.trans_le (qR _ _)⟩
  have aa : ∀g:zY 0 1,qK g i0→qA g i1 →(∀u:qI,0<u.1→u.1<1→g (u,u)≠u) →
      g∈zJ (zm za):=fun g X J bd=>by
    have a0:(0:qa)∈q0 g:=q5.mpr (X.2 i0).1;have U:(1:qa)∈q0 g:=q5.mpr (J i1).1
    have af : ∀r∈vF (0:qa) 1,r∉q0 g:=fun r S b5=> bd ⟨r,S.1.le,S.2.le⟩ S.1 S.2 (q5.mp b5)
    have ay:z6 X J a0 U vt=g:=by ext;rfl
    rcases ju X J a0 U vt af with
      ⟨_,ψ,_,ae,_,T⟩|⟨_,ψ,_,ae,_,T⟩
    · rw[ay] at T;exact subset_closure ⟨ψ,qb ae,T⟩
    · rw[ay] at T;rw[←T];exact kA (qb ae) aP
  have aE:ISem⊆zJ (zm za):=by
    rintro m ⟨hm,hz⟩;rw[zb];intro ε K;obtain⟨M,hM⟩:=exists_nat_gt (4/ε)
    have aO:0<M:=Nat.pos_of_ne_zero fun h0=>by
      rw[h0] at hM;norm_num at hM;linarith [k0 (by norm_num:(0:qa)<4) K]
    have aL:2/(M:qa) < ε/2:=by
      have W:(0:qa)<M:=Nat.cast_pos.mpr aO;rw[div_lt_iff₀ W];have:=(div_lt_iff₀ K).mp hM;nlinarith
    let E:=q0 m;have am:=xu m;have a0:(0:qa)∈E:=q5.mpr (hm.2 i0).1;have U:(1:qa)∈E:=q5.mpr (hz i1).1
    let I (i : ℕ):Finset qa:=
      let r:=(i:qa)/(M:qa)
      @ite _ (r∈E) (qY _) {r} {qM E r,qS E r}
    let F:Finset qa:=insert 0 (insert 1 ((Finset.range (M+1)).biUnion I));have Z : ∀r∈F,r∈E:=by
      intro r S;simp only[F,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_range] at S
      rcases S with rfl|rfl|⟨i,hi,ai⟩
      · exact a0
      · exact U
      · have a6:(i:qa)/M∈qd (0:qa) 1:=
          ⟨by positivity,(zW (Nat.cast_pos.mpr aO)).mpr
            (by exact_mod_cast Nat.le_of_lt_succ hi)⟩
        dsimp only[I] at ai;by_cases Q:(i:qa)/(M:qa)∈E
        · rw[qO Q] at ai;rw[Finset.mem_singleton.mp ai];exact Q
        · rw[zL Q] at ai;rcases Finset.mem_insert.mp ai with rfl|h2
          · exact(zt am a0 U a6 Q).1
          · rw[Finset.mem_singleton.mp h2];exact(zt am a0 U a6 Q).2.1
    have bk:(0:qa)∈F:=Finset.mem_insert_self 0 _;have ba:(1:qa)∈F:=v5 (Finset.mem_insert_self 1 _)
    let k:=F.card-1;have a4:0<k:=by
      have h2:2≤F.card:=by
        have:({0,1} : Finset qa)⊆F:=fun r S=>by
          simp only[Finset.mem_insert,Finset.mem_singleton] at S;rcases S with rfl|rfl<;>assumption
        exact(by norm_num:({0,1} : Finset qa).card=2)▸Finset.card_le_card this
      omega
    have O:F.card=k+1:=by omega
    let pts:Fin (k+1)→qa:=fun j=>F.orderEmbOfFin O j;have o:zV pts:=(F.orderEmbOfFin O).strictMono
    have t : ∀j,pts j∈F:=fun j=>F.orderEmbOfFin_mem O j;have C : ∀r∈F,∃j,pts j=r:=fun r S=>by
      have:r∈Set.range (F.orderEmbOfFin O):=by
        rw[Finset.range_orderEmbOfFin];exact S
      exact this
    have P:pts ⟨0,by omega⟩=0:=qZ
      (by obtain⟨j,hj⟩:=C 0 bk;rw[←hj];exact o.monotone (Fin.zero_le j))
      (Z _ (t _)).1.1
    have V:pts ⟨k,by omega⟩=1:=qZ (Z _ (t _)).1.2
      (by obtain⟨j,hj⟩:=C 1 ba;rw[←hj]
          exact o.monotone (Fin.le_last j))
    have ao : ∀(j : ℕ) (hj:j<k),(∀r∈vF (pts ⟨j,by omega⟩) (pts ⟨j+1,by omega⟩),r∉E) ∨
        pts ⟨j+1,by omega⟩-pts ⟨j,by omega⟩≤2/(M:qa):=fun j hj=>by
      by_cases az:pts ⟨j+1,by omega⟩-pts ⟨j,by omega⟩≤2/(M:qa)
      · exact z1 az
      · left
        have bm:=qH az;have W:(0:qa)<M:=Nat.cast_pos.mpr aO;let i:=Nat.floor (pts ⟨j,by omega⟩*M)+1
        have aA:=(Z _ (t ⟨j,by omega⟩)).1;have ax:=(Z _ (t ⟨j+1,by omega⟩)).1
        have aC:pts ⟨j,by omega⟩<(i:qa)/M:=by
          rw[lt_div_iff₀ W];dsimp[i];push_cast;exact Nat.lt_floor_add_one _
        have ar:(i:qa)/M<pts ⟨j+1,by omega⟩:=by
          have G:(i:qa)/M≤pts ⟨j,by omega⟩+1/M:=by
            have aG:pts ⟨j,by omega⟩+1/(M:qa)=(pts ⟨j,by omega⟩*M+1)/M:=by field_simp
            rw[aG,x3 W];dsimp[i];push_cast
            linarith [Nat.floor_le (zk aA.1 W.le)]
          have h2:1/(M:qa)<2/(M:qa):=vz (by norm_num) W;linarith
        have aH:i<M+1:=by
          have:(i:qa)<M:=(k4 W).mp (ar.trans_le ax.2)
          have:i<M:=by exact_mod_cast this
          omega
        have ah : ∀r∈F,¬(pts ⟨j,by omega⟩ < r∧r<pts ⟨j+1,by omega⟩):=by
          rintro r S ⟨G,h2⟩;obtain⟨q,rfl⟩:=C r S;have bl:j<q.1:=by
            by_contra bq;exact G.not_ge (o.monotone (Fin.mk_le_mk.mpr (by omega)))
          have bp:q.1<j+1:=by
            by_contra bo;exact h2.not_ge (o.monotone (Fin.mk_le_mk.mpr (by omega)))
          omega
        by_cases ap:(i:qa)/M∈E
        · exfalso;refine ah ((i:qa)/M) ?_ ⟨aC,ar⟩
          refine v5 (v5 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr aH,?_⟩))
          dsimp only[I];rw[qO ap];exact Finset.mem_singleton_self _
        · have a6:(i:qa)/M∈qd (0:qa) 1:=⟨aA.1.trans aC.le,ar.le.trans ax.2⟩
          have hp:=zt am a0 U a6 ap
          have b7:qM E ((i:qa)/M)∈F:=v5 (v5 (Finset.mem_biUnion.mpr
              ⟨i,Finset.mem_range.mpr aH,by dsimp only[I];rw[zL ap];simp⟩))
          have bc:qS E ((i:qa)/M)∈F:=v5 (v5 (Finset.mem_biUnion.mpr
              ⟨i,Finset.mem_range.mpr aH,by dsimp only[I];rw[zL ap];simp⟩))
          have bi:qM E ((i:qa)/M)≤pts ⟨j,by omega⟩:=q9 fun h=>ah _ b7 ⟨h,hp.2.2.2.1.trans ar⟩
          have b9:pts ⟨j+1,by omega⟩≤qS E ((i:qa)/M):=q9 fun h=>ah _ bc ⟨aC.trans hp.2.2.2.2.1,h⟩
          exact fun r S=>hp.2.2.2.2.2.2 r ⟨bi.trans_lt S.1,S.2.trans_le b9⟩
    have a7 : ∀(j : ℕ) (hj:j<k),∃g:zY 0 1,qK g i0∧qA g i1∧g∈zJ (zm za) ∧
          let a:=pts ⟨j,by omega⟩;let b:=pts ⟨j+1,by omega⟩
          ∀x y:qI,x.1∈qd a b→y.1∈qd a b →
            |(a+(b-a)*(g (qg ((x.1-a)/(b-a)),
                                qg ((y.1-a)/(b-a)))).1)-(m (x,y)).1| < ε/2:=by
      intro j hj;let a:=pts ⟨j,by omega⟩;let b:=pts ⟨j+1,by omega⟩
      have B:a∈E:=Z _ (t _);have A:b∈E:=Z _ (t _);have N:a<b:=o (Fin.mk_lt_mk.mpr (jW j))
      have Y:0<b-a:=zH.mpr N;rcases ao j hj with af|b4
      · let h:=zg N
        let g:=qk h (z6 hm hz B A N);have X:qK g i0:=by
          rw[←xg N];refine qG h
            ⟨fun u v w=>qb (by
              let l (q:qd a b):qI:=⟨q.1,B.1.1.trans q.2.1,q.2.2.trans A.1.2⟩
              have hv : ∀p r,(z6 hm hz B A N (p,r)).1=(m (l p,l r)).1:=fun _ _=>rfl
              have hL : ∀p r,l (z6 hm hz B A N (p,r))=m (l p,l r):=fun _ _=>rfl;rw[hv,hv,hL,hL]
              exact qq qn (hm.1 (l u) (l v) (l w))),
             fun u=> ?_⟩
          have aU:m (⟨a,B.1⟩,⟨a,B.1⟩)=⟨a,B.1⟩:=q5.mp B
          have G:=(vg hm hz).2.2.2.2 ⟨a,B.1⟩ ⟨a,B.1⟩
            ⟨u.1,B.1.1.trans u.2.1,u.2.2.trans A.1.2⟩ aU (zA ⟨qE a,u.2.1⟩)
          have h2:=((vg hm hz).1 _ ⟨a,B.1⟩).trans G
          exact⟨qb ((qq qn G).trans (qf u.2.1)),qb ((qq qn h2).trans (qf u.2.1))⟩
        have J:qA g i1:=by
          rw[←z9 N];refine zj h fun u=> ?_
          have aZ:m (⟨b,A.1⟩,⟨b,A.1⟩)=⟨b,A.1⟩:=q5.mp A
          have G:=(vg hm hz).2.2.2.2 ⟨b,A.1⟩ ⟨u.1,B.1.1.trans u.2.1,u.2.2.trans A.1.2⟩ ⟨b,A.1⟩
            aZ (zA ⟨u.2.2,qE b⟩)
          have h2:=((vg hm hz).1 ⟨b,A.1⟩ _).trans G
          exact⟨qb ((qq qn h2).trans (qf u.2.2)),qb ((qq qn G).trans (qf u.2.2))⟩
        have aY : ∀u:qI,0<u.1→u.1<1→g (u,u)≠u:=fun u br bn bg=>by
          let w:=h.symm u
          have b1:w.1∈vF a b:=by dsimp[w,h,zg];constructor<;>nlinarith
          have:z6 hm hz B A N (w,w)=w:=h.injective (by simpa[g,qk,w] using bg)
          exact af w.1 b1 (q5.mpr (qb (by have b6:=qq qn this;exact b6)))
        refine⟨g,X,J,aa g X J aY,fun x y hx hy=> ?_⟩
        have aJ:qg ((x.1-a)/(b-a))=h ⟨x.1,hx⟩:=qr ⟨qV (zo.mpr hx.1) Y.le,(zW Y).mpr (kP hx.2 a)⟩
        have aD:qg ((y.1-a)/(b-a))=h ⟨y.1,hy⟩:=qr ⟨qV (zo.mpr hy.1) Y.le,(zW Y).mpr (kP hy.2 a)⟩
        rw[aJ,aD];have bb:(g (h ⟨x.1,hx⟩,h ⟨y.1,hy⟩)).1=((m (x,y)).1-a)/(b-a):=by
          simp only[g,qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];rfl
        rw[bb,mul_div_cancel₀ _ Y.ne',xK,xP,x5];exact x4 K
      · refine⟨za,xn,xf,subset_closure ⟨Homeomorph.refl qI,rfl,by ext;simp[qk]⟩,fun x y hx hy=> ?_⟩
        have aM:=(z6 hm hz B A N (⟨x.1,hx⟩,⟨y.1,hy⟩)).2;change a≤(m (x,y)).1∧(m (x,y)).1≤b at aM
        have hv:=(za (qg ((x.1-a)/(b-a)),qg ((y.1-a)/(b-a)))).2
        have bj:a≤a+(b-a)*(za _).1∧a+(b-a)*(za _).1≤b:=⟨kl (zk Y.le hv.1),
           by linarith [zr Y.le hv.2]⟩
        rw[jr];constructor<;>linarith
    have aX : ∀(j : ℕ) (be:1≤j) (bf:j≤k),∃g:zY 0 1,qA g i1∧g∈zJ (zm za) ∧
          let b:=pts ⟨j,by omega⟩
          ∀x y:qI,x.1≤b→y.1≤b →
            |b*(g (qg (x.1/b),qg (y.1/b))).1-(m (x,y)).1| < ε/2:=by
      intro j be bf
      induction j with
      | zero=>omega
      | succ n ih=>
        by_cases b8:n=0
        · subst b8
          obtain⟨g,_,J,ac,aI⟩:=a7 0 a4;refine⟨g,J,ac,fun x y hx hy=> ?_⟩
          have G:=aI x y ⟨P.symm▸x.2.1,hx⟩ ⟨P.symm▸y.2.1,hy⟩;simp only[P,sub_zero,zero_add] at G
          exact G
        · obtain⟨b2,a1,ab,au⟩:=ih (by omega) (by omega)
          obtain⟨an,a3,a5,ak,aq⟩:=a7 n (by omega);let d:=pts ⟨n,by omega⟩;let s:=pts ⟨n+1,by omega⟩
          have a2:0<d:=P▸o (Fin.mk_lt_mk.mpr (by omega:0<n));have H:d<s:=o (Fin.mk_lt_mk.mpr (jW n))
          have f:0<s:=a2.trans H;let c:=d/s;have aT:0<c:=k0 a2 f;have a8:c<1:=(k4 f).mpr H
          let g:=vZ aT a8 b2 an a1 a3;have J:qA g i1:=fun u=>by
            have aw:qg ((1-c)/(1-c))=i1:=qb (by
              rw[kH (zH.mpr a8).ne',qr ⟨qx,qE 1⟩];rfl)
            refine⟨qb ?_,qb ?_⟩
            · dsimp[g,vZ];split_ifs with G h2
              · exfalso;exact a8.not_ge G.1
              · change c+(1-c)*(an (qg ((1-c)/(1-c)),_)).1=1;rw[aw,(a5 _).1];change c+(1-c)*1=1;ring
              · exact qm u.2.2
            · dsimp[g,vZ];split_ifs with G h2
              · exfalso;exact a8.not_ge G.2
              · change c+(1-c)*(an (_,qg ((1-c)/(1-c)))).1=1;rw[aw,(a5 _).2];change c+(1-c)*1=1;ring
              · exact qf u.2.2
          refine⟨g,J,kh aT a8 a1 a3 ab ak,fun x y hx hy=> ?_⟩
          have aJ:(qg (x.1/s)).1=x.1/s:=by
            rw[qr ⟨qV x.2.1 f.le,(zW f).mpr hx⟩]
          have aD:(qg (y.1/s)).1=y.1/s:=by
            rw[qr ⟨qV y.2.1 f.le,(zW f).mpr hy⟩]
          dsimp[g,vZ];rw[aJ,aD];have ag : ∀r:qa,r/s≤c↔r≤d:=fun r=>x3 f
          have al : ∀r:qa,c ≤ r/s↔d ≤ r:=fun r=>x3 f;simp only[ag,al];split_ifs with aQ aR
          · have G : ∀r:qa,r/s/c=r/d:=fun r=>by
              dsimp[c];field_simp
            rw[G,G,←mul_assoc,show s*c=d from mul_div_cancel₀ d f.ne'];exact au x y aQ.1 aQ.2
          · have G : ∀r:qa,(r/s-c)/(1-c)=(r-d)/(s-d):=fun r=>by
              have:s-d≠0:=(zH.mpr H).ne';have:1-c≠0:=(zH.mpr a8).ne';dsimp[c];field_simp
            have h2 : ∀v:qa,s*(c+(1-c)*v)=d+(s-d)*v:=fun v=>by
              dsimp[c];field_simp
            rw[G,G,h2];exact aq x y ⟨aR.1,hx⟩ ⟨aR.2,hy⟩
          · have D:d∈E:=Z _ (t _)
            have aj:m (⟨d,D.1⟩,⟨d,D.1⟩)=⟨d,D.1⟩:=q5.mp D;have b0:(x.1≤d∧d≤y.1)∨(y.1≤d∧d≤x.1):=by
              rcases qv x.1 d with h'|h'
              · exact zA ⟨h',q9 fun aF=>aQ ⟨h',aF.le⟩⟩
              · exact z1 ⟨q9 fun aF=>aR ⟨h',aF.le⟩,h'⟩
            have b3:(m (x,y)).1=max x.1 y.1:=qq qn ((vg hm hz).2.2.2.2 ⟨d,D.1⟩ x y aj b0)
            have bh:s*max (x.1/s) (y.1/s)=max x.1 y.1:=by
              rcases qv x.1 y.1 with aW|aV
              · rw[qf (zf aW f.le),qf aW,mul_div_cancel₀ _ f.ne']
              · rw[qm (zf aV f.le),qm aV,mul_div_cancel₀ _ f.ne']
            rw[bh,b3,xP,x5];exact x4 K
    obtain⟨g,_,ac,aI⟩:=aX k a4 (qE k);obtain⟨w,hw,a9⟩:=zb.mp ac (ε/2) (x4 K)
    have X:dist g m ≤ ε/2:=(zc (x4 K).le).mpr fun⟨x,y⟩=>by
      have hd:=aI x y (V.symm▸x.2.2) (V.symm▸y.2.2)
      simp only[V,div_one,one_mul,zu] at hd;exact hd.le
    refine⟨w,hw,?_⟩
    linarith [dist_triangle m g w,j2 g m,j2 w g]
  have av:zJ (zm za)=ISem:=Subset.antisymm (L.closure_subset_iff.mpr (kN xn xf)) aE
  have aS:zJ (zm xv)=ISem:=Subset.antisymm (L.closure_subset_iff.mpr (kN ji v7)) (by
      rw[←av];refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨φ,h0,rfl⟩;exact kA h0 aB)
  exact⟨av,aS⟩
private theorem va : zm qW = {qW} := by
 ext m;constructor
 · rintro⟨φ,h0,rfl⟩
   have a:=zR h0 (xb h0);ext⟨x,y⟩
   obtain⟨u,rfl⟩ : ∃u,φ u=x:=⟨φ.symm x,φ.apply_symm_apply x⟩
   obtain⟨v,rfl⟩ : ∃v,φ v=y:=⟨φ.symm y,φ.apply_symm_apply y⟩
   simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
   change (φ ⟨max u.1 v.1,z4 u.2.1,q4 u.2.2 v.2.2⟩).1=max (φ u).1 (φ v).1;rcases qv u.1 v.1 with h|h
   · have:(⟨max u.1 v.1,z4 u.2.1,q4 u.2.2 v.2.2⟩:qI)=v:=qb (qf h);rw[this,qf (a.monotone (qP.mp h))]
   · have:(⟨max u.1 v.1,z4 u.2.1,q4 u.2.2 v.2.2⟩:qI)=u:=qb (qm h);rw[this,qm (a.monotone (qP.mp h))]
 · rintro rfl;exact⟨Homeomorph.refl qI,rfl,by ext;simp[qk]⟩
private theorem jD {m : zY 0 1} (hm : qK m i0) (hz : qA m i1) : qW ∈ zJ (zm m) := by
 rw[zb];intro ε ac;have a9:qW∈zJ (zm za):=xH.1.symm▸⟨xx,xa⟩;have aa:qW∈zJ (zm xv):=xH.2.symm▸⟨xx,xa⟩
 let E:=q0 m;have I:=xu m;have R:(0:qa)∈E:=q5.mpr (hm.2 i0).1;have W:(1:qa)∈E:=q5.mpr (hz i1).1
 have J : ∀(i j:qa) (A:i∈E) (B:j∈E) (c:i<j),(∀r∈vF i j,r∉E) →∃O:qd i j≃ₜqd i j,
  zV (fun u:qd i j=>(O u).1) ∧
  (O ⟨i,qE i,c.le⟩).1=i∧(O ⟨j,c.le,qE j⟩).1=j ∧
  ∀u v:qd i j,
   |(qk O (z6 hm hz A B c) (u,v)).1-max u.1 v.1| < ε/2:=by
  intro i j A B c t;let h:=zg c;have ay:zV (fun u:qI=>(h.symm u).1):=fun T S hu=>by
   have aS:T.1<S.1:=hu;change i+(j-i)*T.1 < i+(j-i)*S.1;linarith [kk aS (zH.mpr c)]
  have a2 : ∀(U:zY 0 1),qW∈zJ (zm U) →∀(V:qI≃ₜqd i j),zV (fun u:qI=>(V u).1) →
   (V i0).1=i→(V i1).1=j →
   qk V U=z6 hm hz A B c →
   ∃O:qd i j≃ₜqd i j,zV (fun u:qd i j=>(O u).1) ∧
    (O ⟨i,qE i,c.le⟩).1=i∧(O ⟨j,c.le,qE j⟩).1=j ∧
    ∀u v:qd i j,
     |(qk O (z6 hm hz A B c) (u,v)).1-max u.1 v.1| < ε/2:=by
   intro U aq V a1 a4 a5 a3;obtain⟨w,⟨χ,hχ0,rfl⟩,hdw⟩:=zb.mp aq (ε/2) (x4 ac);have ah:=xb hχ0
   have aD:=zR hχ0 ah;let O:=V.symm.trans (χ.trans h.symm)
   have aH:zV (fun u:qd i j=>(V.symm u).1):=fun a b a6=>by
    by_contra aM
    rcases q3 (q9 aM) with X|L
    · exact a6.ne (by have h':=qq V (qb X);simp only[Homeomorph.apply_symm_apply] at h';exact
                       h'.symm)
    · have:=a1 (qF.mp L)
      simp only[Homeomorph.apply_symm_apply] at this;exact(qF.mpr a6).not_gt this
   refine⟨O,fun a b a6=>ay (qF.mp (aD (qF.mp (aH a6)))),?_,?_,fun u v=> ?_⟩
   · have hs:V.symm ⟨i,qE i,c.le⟩=i0:=V.injective (by rw[V.apply_symm_apply];exact qb a4.symm)
     change (h.symm (χ (V.symm ⟨i,qE i,c.le⟩))).1=i;rw[hs,hχ0];change i+(j-i)*0=i;ring
   · have hs:V.symm ⟨j,c.le,qE j⟩=i1:=V.injective (by rw[V.apply_symm_apply];exact qb a5.symm)
     change (h.symm (χ (V.symm ⟨j,c.le,qE j⟩))).1=j;rw[hs,ah];change i+(j-i)*1=j;ring
   · have aw:qk O (z6 hm hz A B c) =
      qk h.symm (qk χ U):=by
      rw[←a3];ext p;simp[O,qk,Homeomorph.trans_apply]
     have hd:0<j-i:=zH.mpr c;have aU:max u.1 v.1=i+(j-i)*max (h u).1 (h v).1:=by
      change max u.1 v.1=i+(j-i)*max ((u.1-i)/(j-i)) ((v.1-i)/(j-i));rcases qv u.1 v.1 with aE|aF
      · rw[qf aE,qf (zf (kP aE i) hd.le),mul_div_cancel₀ _ hd.ne',xK]
      · rw[qm aF,qm (zf (kP aF i) hd.le),mul_div_cancel₀ _ hd.ne',xK]
     have aK:(qk h.symm (qk χ U) (u,v)).1 =i+(j-i)*(qk χ U (h u,h v)).1:=rfl;rw[aw,aK,aU]
     have X : ∀p q:qa,(i+(j-i)*p)-(i+(j-i)*q)=(j-i)*(p-q):=
      fun _ _=>by ring
     rw[X,abs_mul,jl hd]
     have av:j-i≤1:=by linarith [A.1.1,B.1.2]
     exact(zE (xU _) av).trans_lt ((qT (h u,h v)).trans_lt
      (by rwa[j2] at hdw))
  rcases ju hm hz A B c t with
   ⟨_,V,a1,a4,a5,a3⟩|⟨_,V,a1,a4,a5,a3⟩
  · exact a2 za a9 V (fun a b h'=>a1 h') a4 a5 a3
  · exact a2 xv aa V (fun a b h'=>a1 h') a4 a5 a3
 let G (i j:qa) (A:i∈E) (B:j∈E) (c:i<j) (t : ∀r∈vF i j,r∉E):=kd (J i j A B c t)
 have H:=fun i j A B c t=> vd (J i j A B c t)
 let F (x:qI):qI:=@dite _ (x.1∈E) (qY _) (fun _=>x) fun P=>
  let g:=zt I R W x.2 P
  if ε/2≤qS E x.1-qM E x.1 then
   let w:=G _ _ g.1 g.2.1 (g.2.2.2.1.trans g.2.2.2.2.1) g.2.2.2.2.2.2
    ⟨x.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩
   ⟨w.1,g.2.2.1.trans w.2.1,w.2.2.trans g.2.2.2.2.2.1⟩
  else x
 have o : ∀x:qI,x.1∈E→F x=x:=fun x P=>jA P
 have k : ∀x:qI,x.1∉E → ¬ε/2≤qS E x.1-qM E x.1 →
  F x=x:=fun x P hb=>by dsimp only[F];rw[dif_neg P];exact dif_neg hb
 have D : ∀(i j:qa) (A:i∈E) (B:j∈E) (c:i<j) (t : ∀r∈vF i j,r∉E) (l:ε/2≤j-i) (x:qI) (P:x.1∈qd i j),
  (F x).1=(G i j A B c t ⟨x.1,P⟩).1:=by
  intro i j A B c t l x P;obtain⟨_,al,ai,_⟩:=H i j A B c t;by_cases K:x.1∈E
  · rw[o x K]
    rcases q3 P.1 with X|aP
    · have:(⟨x.1,P⟩:qd i j)=⟨i,qE i,c.le⟩:=qb X.symm;rw[this,al,X]
    · have X:x.1=j:=qZ P.2 (q9 fun L=>t x.1 ⟨aP,L⟩ K)
      have:(⟨x.1,P⟩:qd i j)=⟨j,c.le,qE j⟩:=qb X;rw[this,ai,X]
  · have aA:x.1∈vF i j:=⟨qy P.1 fun h=>K (h▸A),qy P.2 fun h=>K (h.symm▸B)⟩
    obtain⟨hL,hR⟩:=vX I R W A B A.1.1 B.1.2 t aA
    have ap:ε/2≤qS E x.1-qM E x.1:=by rwa[hL,hR]
    dsimp only[F];rw[dif_neg K,qO ap]
    have aJ : ∀(a b:qa) (ha:a∈E) (hb:b∈E) (a6:a<b) (hg : ∀r∈vF a b,r∉E) (h1:a≤x.1) (h2:x.1≤b),
     a=i→b=j →
     (G a b ha hb a6 hg ⟨x.1,h1,h2⟩).1=(G i j A B c t ⟨x.1,P⟩).1:=by
     rintro a b ha hb a6 hg h1 h2 rfl rfl;rfl
    exact aJ _ _ _ _ _ (by rw[hL,hR];exact t) (hL.symm▸P.1) (hR.symm▸P.2) hL hR
 have C : ∀(x:qI) (P:x.1∉E),
  qM E x.1<(F x).1∧(F x).1<qS E x.1:=fun x P=>by
  have g:=zt I R W x.2 P;by_cases l:ε/2≤qS E x.1-qM E x.1
  · have c:=g.2.2.2.1.trans g.2.2.2.2.1
    obtain⟨aj,al,ai,_⟩:=H _ _ g.1 g.2.1 c g.2.2.2.2.2.2
    rw[D _ _ g.1 g.2.1 c g.2.2.2.2.2.2 l x ⟨g.2.2.2.1.le,g.2.2.2.2.1.le⟩]
    have am:=aj (a:=⟨qM E x.1,qE _,c.le⟩) (b:=⟨x.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩) (qF.mp g.2.2.2.1)
    have an:=aj (a:=⟨x.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩)
     (b:=⟨qS E x.1,c.le,qE _⟩) (qF.mp g.2.2.2.2.1)
    exact⟨by linarith,by linarith⟩
  · rw[k x P l];exact⟨g.2.2.2.1,g.2.2.2.2.1⟩
 have N:zV F:=fun x y aI=>by
  have L:x.1<y.1:=qF.mpr aI;change (F x).1<(F y).1;by_cases K:x.1∈E<;>by_cases Q:y.1∈E
  · rw[o x K,o y Q];exact L
  · rw[o x K];exact(kG (s:=E∩qd 0 y.1) ⟨y.1,fun _ h=>h.2.2⟩ ⟨K,x.2.1,L.le⟩).trans_lt (C y Q).1
  · rw[o y Q];exact(C x K).2.trans_le (csInf_le ⟨x.1,fun _ h=>h.2.1⟩ ⟨Q,L.le,y.2.2⟩)
  · have n:=zt I R W x.2 K
    by_cases a7:y.1<qS E x.1
    · have c:=n.2.2.2.1.trans n.2.2.2.2.1
      by_cases l:ε/2≤qS E x.1-qM E x.1
      · rw[D _ _ n.1 n.2.1 c n.2.2.2.2.2.2 l x ⟨n.2.2.2.1.le,n.2.2.2.2.1.le⟩,
         D _ _ n.1 n.2.1 c n.2.2.2.2.2.2 l y ⟨n.2.2.2.1.le.trans L.le,a7.le⟩]
        exact(H _ _ n.1 n.2.1 c n.2.2.2.2.2.2).1 (qF.mp L)
      · obtain⟨hL,hR⟩:=vX I R W n.1 n.2.1 n.2.2.1
         n.2.2.2.2.2.1 n.2.2.2.2.2.2 ⟨n.2.2.2.1.trans L,a7⟩
        have ao : ¬ε/2≤qS E y.1-qM E y.1:=by rwa[hL,hR]
        rw[k x K l,k y Q ao];exact L
    · exact(C x K).2.trans_le
       ((kG (s:=E∩qd 0 y.1) ⟨y.1,fun _ h=>h.2.2⟩ ⟨n.2.1,
        n.2.2.1.trans (n.2.2.2.1.trans n.2.2.2.2.1).le,q9 a7⟩).trans
        (C y Q).1.le)
 have ab:kT F:=fun y=>by
  by_cases Q:y.1∈E
  · exact⟨y,o y Q⟩
  · have g:=zt I R W y.2 Q
    by_cases l:ε/2≤qS E y.1-qM E y.1
    · have c:=g.2.2.2.1.trans g.2.2.2.2.1
      let O:=G _ _ g.1 g.2.1 c g.2.2.2.2.2.2;let u:=O.symm ⟨y.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩
      let x:qI:=⟨u.1,g.2.2.1.trans u.2.1,u.2.2.trans g.2.2.2.2.2.1⟩;refine⟨x,qb ?_⟩
      rw[D _ _ g.1 g.2.1 c g.2.2.2.2.2.2 l x u.2];change (O u).1=y.1;simp[u]
    · exact⟨y,k y Q l⟩
 let Y:qI≃ₜqI:=(StrictMono.orderIsoOfSurjective F N ab).toHomeomorph
 have ax : ∀x,Y x=F x:=fun _=>rfl;have az:Y i0=i0:=o i0 R
 refine⟨qk Y m,⟨Y,az,rfl⟩,jE ((zc (x4 ac).le).mpr fun⟨y₁,y₂⟩=> ?_) (kQ ac)⟩
 rw[j2];obtain⟨d,rfl⟩ : ∃d,Y d=y₁:=⟨Y.symm y₁,Y.apply_symm_apply y₁⟩
 obtain⟨f,rfl⟩ : ∃f,Y f=y₂:=⟨Y.symm y₂,Y.apply_symm_apply y₂⟩
 have hL:(qk Y m (Y d,Y f)).1=(F (m (d,f))).1:=by
  simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];rfl
 change |(qk Y m (Y d,Y f)).1-max (Y d).1 (Y f).1| ≤ ε/2;rw[hL,ax,ax]
 by_cases a8 : ∃e∈E,min d.1 f.1≤e∧e≤max d.1 f.1
 · obtain⟨e,he,am,an⟩:=a8
   have aG:m (⟨e,he.1⟩,⟨e,he.1⟩)=⟨e,he.1⟩:=q5.mp he;have aC:(d.1≤e∧e ≤ f.1)∨(f.1≤e∧e≤d.1):=by
    rcases qv d.1 f.1 with h|h
    · exact zA ⟨by rwa[qo h] at am,by rwa[qf h] at an⟩
    · exact z1 ⟨by rwa[qh h] at am,by rwa[qm h] at an⟩
   have ad:=(vg hm hz).2.2.2.2 ⟨e,he.1⟩ d f aG aC;rcases qv d.1 f.1 with h|h
   · have af:m (d,f)=f:=ad.trans (qb (qf h))
     have ae:(F d).1≤(F f).1:=N.monotone (qP.mp h);rw[af,qf ae,xP,x5];exact(x4 ac).le
   · have af:m (d,f)=d:=ad.trans (qb (qm h))
     have ae:(F f).1≤(F d).1:=N.monotone (qP.mp h);rw[af,qm ae,xP,x5];exact(x4 ac).le
 · have ak:d.1∉E:=fun h=>a8 ⟨d.1,h,ql _ _,qp _ _⟩
   have g:=zt I R W d.2 ak
   have a0:qM E d.1 < f.1:=qH fun h=> a8 ⟨_,g.1,by rwa[qh (h.trans g.2.2.2.1.le)],
    g.2.2.2.1.le.trans (qp _ _)⟩
   have Z:f.1<qS E d.1:=qH fun h=> a8 ⟨_,g.2.1,(ql _ _).trans g.2.2.2.2.1.le,
    by rwa[qf (g.2.2.2.2.1.le.trans h)]⟩
   have c:=g.2.2.2.1.trans g.2.2.2.2.1;let gR:=z6 hm hz g.1 g.2.1 c
   have M:(m (d,f)).1∈qd (qM E d.1) (qS E d.1):=
    (gR (⟨d.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩,⟨f.1,a0.le,Z.le⟩)).2
   by_cases l:ε/2≤qS E d.1-qM E d.1
   · let O:=G _ _ g.1 g.2.1 c g.2.2.2.2.2.2
     obtain⟨_,_,_,au⟩:=H _ _ g.1 g.2.1 c g.2.2.2.2.2.2;let T:=O ⟨d.1,g.2.2.2.1.le,g.2.2.2.2.1.le⟩
     let S:=O ⟨f.1,a0.le,Z.le⟩
     rw[D _ _ g.1 g.2.1 c g.2.2.2.2.2.2 l (m (d,f)) M,
      D _ _ g.1 g.2.1 c g.2.2.2.2.2.2 l d ⟨g.2.2.2.1.le,g.2.2.2.2.1.le⟩,
      D _ _ g.1 g.2.1 c g.2.2.2.2.2.2 l f ⟨a0.le,Z.le⟩]
     have hd:=(au T S).le
     have aL:(qk O (z6 hm hz g.1 g.2.1 c) (T,S)).1=(O ⟨(m (d,f)).1,M⟩).1:=by
       simp only[qk,ContinuousMap.coe_mk,T,S,Homeomorph.symm_apply_apply];rfl
     rwa[aL] at hd
   · have aO:F d=d:=k d ak l
     have aB:f.1∉E:=g.2.2.2.2.2.2 f.1 ⟨a0,Z⟩
     obtain⟨aV,aQ⟩:=vX I R W g.1 g.2.1 g.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2 ⟨a0,Z⟩;have aW:F f=f:=by
      have : ¬ε/2≤qS E f.1-qM E f.1:=by rwa[aV,aQ]
      exact k f aB this
     have aR:F (m (d,f))=m (d,f):=by
      by_cases ag:(m (d,f)).1∈E
      · exact o _ ag
      · have ar:(m (d,f)).1∈vF (qM E d.1) (qS E d.1):=⟨qy M.1 fun h=>ag (h▸g.1),
         qy M.2 fun h=>ag (h.symm▸g.2.1)⟩
        obtain⟨aN,aT⟩:=vX I R W g.1 g.2.1 g.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2 ar
        have : ¬ε/2≤qS E (m (d,f)).1-qM E (m (d,f)).1:=by
         rwa[aN,aT]
        exact k _ ag this
     rw[aO,aW,aR,zi (zo.mpr ((vg hm hz).2.1 d f))];linarith [M.2,g.2.2.2.1.le.trans (qp d.1 f.1)]
private theorem kS {m : zY 0 1} (i : qK m i0) (g : qA m i1) : zI (zm m) ↔ m = qW := by
 refine⟨fun d=> ?_,fun h=>by
  rw[h,va];exact xT⟩
 have b:qW∈zm m:=d.closure_subset (jD i g);obtain⟨φ,j,f⟩:=b
 have c:φ.symm i0=i0:=φ.injective (by simp[j]);have a:m∈zm qW:=⟨φ.symm,c,by rw[←f,zn]⟩
 rwa[va,j1] at a
private theorem vo :
    (let b (d : zY 0 1) := {t : zY 0 1 | ∃ φ : qI ≃ₜ qI, φ i1 = i1 ∧ qk φ d = t}
     zJ (b ve) = {t : zY 0 1 | qK t i1 ∧ qA t i0} ∧
     zJ (b vu) = {t : zY 0 1 | qK t i1 ∧ qA t i0} ∧
     ∀ t : zY 0 1, qK t i1 → qA t i0 → xi ∈ zJ (b t)) := by
 intro b;have f : ∀d:zY 0 1,qk qL '' zm (qk qL d)=b d:=fun d=>by
  ext t;constructor
  · rintro⟨m,⟨φ,h0,rfl⟩,rfl⟩
    refine⟨qL.trans (φ.trans qL),by simp[xS,h0,xR],?_⟩
    ext p;simp[qk,Homeomorph.trans_apply,jb]
  · rintro⟨i,h1,rfl⟩
    refine⟨qk qL (qk i d),⟨qL.trans (i.trans qL),
     by change qL (i (qL i0))=i0;rw[xR,h1,xS],by
        have h : ∀w:qI,qL (qL w)=w:=qL.left_inv
        ext p;simp[qk,Homeomorph.trans_apply,jb,h]⟩,zn qL _⟩
 let a:Homeomorph (zY 0 1) (zY 0 1):=
  { toFun := qk qL, invFun := qk qL
    left_inv:=zn qL,right_inv:=zn qL
    continuous_toFun:=xo qL
    continuous_invFun:=xo qL}
 have c:qk qL '' {m:zY 0 1|qK m i0∧qA m i1} =
  {t:zY 0 1|qK t i1∧qA t i0}:=by
  ext t;constructor
  · rintro⟨m,⟨hm,hz⟩,rfl⟩;exact⟨xR▸qG qL hm,xS▸zj qL hz⟩
  · rintro⟨ht,hz⟩;exact⟨qk qL t,⟨xS▸qG qL ht,xR▸zj qL hz⟩,zn qL t⟩
 refine⟨?_,?_,fun t ht hz=> ?_⟩
 · rw[←f ve,vE]
   have g:qk qL '' zJ (zm za)=zJ (qk qL '' zm za):=a.image_closure (zm za);rw[←g,xH.1];exact c
 · rw[←f vu,vD]
   have g:qk qL '' zJ (zm xv)=zJ (qk qL '' zm xv):=a.image_closure (zm xv);rw[←g,xH.2];exact c
 · rw[←f t]
   have g:qk qL '' zJ (zm (qk qL t))=zJ (qk qL '' zm (qk qL t)):=a.image_closure (zm (qk qL t))
   rw[←g]
   refine⟨qW,jD (xS▸qG qL ht) (xR▸zj qL hz),?_⟩
   rw[←kj];exact zn qL xi
private noncomputable def zs (m : zY 0 1) : qI :=
 @dite _ (∃z:qI,qA m z) (qY _) (fun h=>kd h) (fun _=>i1)
private theorem zN {m : zY 0 1} (g : qK m i0) (d : zD m) :
 qA m (zs m) ∧ ∀ z : qI, qA m z → z = zs m := by
 obtain⟨z,f,_⟩:=xJ vt g d;have a : ∃w:qI,qA m w:=⟨z,f⟩;have c:qA m (zs m):=by
  have b:zs m=kd a:=jA a;rw[b];exact vd a
 exact⟨c,fun w hw=>vx hw c⟩
private theorem jm : zd zs {m : zY 0 1 | qK m i0 ∧ zD m} := by
 intro a ⟨h,d⟩;rw[ContinuousWithinAt];by_contra g
 rw[vB] at g
 obtain⟨l,i,hbad⟩ : ∃l>0,∀n : ℕ,∃m:zY 0 1,(qK m i0∧zD m)∧dist m a<1/((n:qa)+1) ∧
  l≤dist (zs m) (zs a):=by
  by_contra o
  apply g;intro l i;by_contra s
  apply o;refine⟨l,i,fun n=> ?_⟩
  by_contra q
  apply s;refine⟨1/((n:qa)+1),by positivity,fun m hm hd=> ?_⟩
  exact qH fun r=>q ⟨m,hm,hd,r⟩
 choose seq hseq using hbad
 have c:Tendsto seq q6 (nhds a):=by
  rw[Metric.tendsto_atTop];intro u p;obtain⟨N,A⟩:=exists_nat_gt (1/u)
  refine⟨N,fun n hn=>(hseq n).2.1.trans ?_⟩
  rw[div_lt_iff₀ (by positivity)]
  have:1<u*(N:qa):=by have y:=(div_lt_iff₀ p).mp A;linarith
  have C:(N:qa)≤(n:qa):=Nat.cast_le.mpr hn;nlinarith
 obtain⟨w,_,φ,t,b⟩:=isCompact_univ.tendsto_subseq (fun n=>Set.mem_univ (zs (seq n)))
 have f:qA a w:=fun x=>by
  have v:a (w,x)=w:=by
   have y:Tendsto (fun k=>seq (φ k) (zs (seq (φ k)),x)) q6 (nhds (a (w,x))):=
    continuous_eval.continuousAt.tendsto.comp ((c.comp t.tendsto_atTop).prodMk_nhds
     (b.prodMk_nhds z3))
   have D:Tendsto (fun k=>seq (φ k) (zs (seq (φ k)),x)) q6 (nhds w):=b.congr fun k=>
    (((zN (hseq (φ k)).1.1 (hseq (φ k)).1.2).1 x).1).symm
   exact xk y D
  exact⟨v,(d x w).trans v⟩
 have j:w=zs a:=(zN h d).2 w f;rw[j] at b;obtain⟨K,B⟩:=(Metric.tendsto_atTop.mp b) l i
 exact(B K (qE K)).not_ge (hseq (φ K)).2.2
private noncomputable def zv : qd (-1 : qa) 1 ≃ₜ qI :=
 (zg (by norm_num:(-1:qa)<1)).trans qL
private noncomputable def jH : zY 0 1 := qk zv (q8 ve vG)
private noncomputable def jF : zY 0 1 := qk zv (q8 vu vH)
private noncomputable def xC : zY 0 1 := qk zv (q8 xi xF)
private theorem kJ :
    let Inv := {m : zY 0 1 | qK m i0 ∧ zD m ∧ m (i1, i1) = i0}
    let ISem := {m : zY 0 1 | qK m i0 ∧ qA m i1}
    zI Inv ∧
    jH ∈ Inv ∧ jF ∈ Inv ∧ xC ∈ Inv ∧
    (¬ ∃ φ : qI ≃ₜ qI, qk φ jH = jF) ∧
    (¬ ∃ φ : qI ≃ₜ qI, qk φ jH = xC) ∧
    (¬ ∃ φ : qI ≃ₜ qI, qk φ jF = xC) ∧
    zJ (zm jH) = Inv ∧
    zJ (zm jF) = Inv ∧
    (∀ m ∈ Inv, (zJ (zm m) ∩ zm xC).Nonempty) ∧
    (∀ m ∈ Inv, zI (zm m) ↔ m ∈ zm xC) ∧
    (∀ D ∈ Inv, ∀ C ∈ ISem, dist D C = 1) := by
 intro Inv ISem;have A:zI Inv:=(v0 i0).inter ((jU 0 1).inter (jn (xw (i1,i1)) qe))
 have J:zv ⟨1,by norm_num,qE 1⟩=i0:=by
  simp[zv,z9,xS]
 have am:zv ⟨-1,qE (-1),by norm_num⟩=i1:=by
  simp[zv,xg,xR]
 have G : ∀(T:zY 0 1) (l:qK T i1) (c:qA T i0),
  qk zv (q8 T c)∈Inv:=fun T l c=>by
  obtain⟨M,hc,_,aA⟩:=xV l c;refine⟨J▸qG zv M,xj zv hc,?_⟩
  rw[←am,←J];simp[qk,aA]
 have N : ∀(i d:zY 0 1) (ay:qK i i1) (a2:qA i i0) (ao:qK d i1) (a1:qA d i0),
  (¬ ∃k:qI≃ₜqI,qk k (qk qL i)=qk qL d) →
  ¬ ∃φ:qI≃ₜqI,qk φ (qk zv (q8 i a2)) =
   qk zv (q8 d a1):=by
  intro i d ay a2 ao a1 ap ⟨φ,hφ⟩;let o:=zv.trans (φ.trans zv.symm)
  have aG:qk o (q8 i a2)=q8 d a1:=by
   ext p
   have aM:=qq (fun op:zY 0 1=>(zv.symm (op (zv p.1,zv p.2))).1) hφ
   change (zv.symm (φ (zv (q8 i a2 (zv.symm (φ.symm (zv p.1)),zv.symm (φ.symm (zv p.2))))))).1=_
   exact aM.trans (by
    change (zv.symm (zv (q8 d a1 (zv.symm (zv p.1),zv.symm (zv p.2))))).1=_
    rw[zv.symm_apply_apply,zv.symm_apply_apply,zv.symm_apply_apply])
  obtain⟨χ,aP⟩:=(jY ay a2 ao a1).mp ⟨o,aG⟩;refine ap ⟨qL.trans (χ.trans qL),?_⟩
  have aF : ∀w:qI,qL (qL w)=w:=qL.left_inv;rw[←aP];ext p;simp[qk,Homeomorph.trans_apply,jb,aF]
 have ak : ¬ ∃φ:qI≃ₜqI,qk φ jH=jF:=N ve vu jh vG jj vH
  (by rw[vE,vD];exact vl.2.2)
 have aq : ¬ ∃φ:qI≃ₜqI,qk φ jH=xC:=N ve xi jh vG jg xF
  (by rw[vE,kj];rintro⟨k,Y⟩
      exact vl.1 ⟨k.symm,by rw[←Y,zn]⟩)
 have ar : ¬ ∃φ:qI≃ₜqI,qk φ jF=xC:=N vu xi jj vH jg xF
  (by rw[vD,kj];rintro⟨k,Y⟩
      exact vl.2.1 ⟨k.symm,by rw[←Y,zn]⟩)
 have F : ∀(i d:zY 0 1) (a3:qA i i0) (I:qA d i0),dist (q8 i a3) (q8 d I)≤dist i d:=fun i d a3 I=>
  (zc xB).mpr fun p=>by
   change |qN i p.1.1 p.2.1-qN d p.1.1 p.2.1| ≤ dist i d;dsimp[qN];split_ifs
   · exact qT (f:=i) (g:=d) _
   · rw[show -((i _).1) - -((d _).1) = -((i _).1-(d _).1) by ring,abs_neg];exact qT (f:=i) (g:=d) _
 have O : ∀(y T:zY 0 1) (a6:qK y i1) (R:qA y i0) (l:qK T i1) (c:qA T i0) (o:qd (-1:qa) 1≃ₜqI),
  o ⟨1,by norm_num,qE 1⟩=i0 →
  T∈zJ {t:zY 0 1 | ∃k:qI≃ₜqI,k i1=i1∧qk k y=t} →
  qk o (q8 T c) ∈
   zJ (zm (qk zv (q8 y R))):=by
  intro y T a6 R l c o r av;rw[zb];intro ε aH
  obtain⟨δ,aL,an⟩:=vR.mp ((xo o).continuousAt (x:=q8 T c)) ε aH
  obtain⟨_,⟨k,a0,rfl⟩,hd⟩:=zb.mp av δ aL
  have s:k i0=i0:=qL.injective (by
   have h1:=xb (φ:=qL.trans (k.trans qL))
    (by simp[xR,a0,xS])
   simpa[xS,xR] using h1)
  have V:qA (qk k y) i0:=s▸zj k R;have aC:qK (qk k y) i1:=a0▸qG k a6
  obtain⟨Ψ,aB⟩:=(jY a6 R aC V).mpr ⟨k,rfl⟩
  have al:Ψ ⟨1,by norm_num,qE 1⟩=⟨1,by norm_num,qE 1⟩:=zQ (aB▸qG Ψ (xV a6 R).1) (xV aC V).1
  let χ:=zv.symm.trans (Ψ.trans o);have Q:χ i0=i0:=by
   have:zv.symm i0=⟨1,by norm_num,qE 1⟩:=zv.injective (by simp[J]);simp[χ,this,al,r]
  have K:qk χ (qk zv (q8 y R)) =
   qk o (q8 (qk k y) V):=by
   rw[←aB];ext p;simp[χ,qk,Homeomorph.trans_apply]
  refine⟨qk o (q8 (qk k y) V),⟨χ,Q,K⟩,?_⟩
  rw[j2];exact an ((F (qk k y) T V c).trans_lt (by rwa[j2]))
 have B : ∀a9∈Inv,zm a9⊆Inv:=by
  rintro a9 ⟨aa,ac,aj⟩ _ ⟨φ,h0,rfl⟩;have h1:=xb h0;refine⟨h0▸qG φ aa,xj φ ac,?_⟩
  rw[←h1,←h0];simp[qk,aj]
 have Z:zJ (zm jH)=Inv:=Subset.antisymm (A.closure_subset_iff.mpr (B _ (G _ jh vG)))
  (fun m ⟨M,hc,hi⟩=>by
   obtain⟨T,l,_,_,o,c,rfl⟩:=(vW M hc).mp hi;have r:o ⟨1,by norm_num,qE 1⟩=i0:=zQ (qG o (xV l c).1) M
   exact O ve T jh vG l c o r (vo.1.symm▸⟨l,c⟩))
 have a4:zJ (zm jF)=Inv:=Subset.antisymm (A.closure_subset_iff.mpr (B _ (G _ jj vH)))
  (fun m ⟨M,hc,hi⟩=>by
   obtain⟨T,l,_,_,o,c,rfl⟩:=(vW M hc).mp hi;have r:o ⟨1,by norm_num,qE 1⟩=i0:=zQ (qG o (xV l c).1) M
   exact O vu T jj vH l c o r (vo.2.1.symm▸⟨l,c⟩))
 have H : ∀m∈Inv,(zJ (zm m)∩zm xC).Nonempty:=by
  rintro m ⟨M,hc,hi⟩;obtain⟨T,l,_,_,o,c,rfl⟩:=(vW M hc).mp hi
  have r:o ⟨1,by norm_num,qE 1⟩=i0:=zQ (qG o (xV l c).1) M;let w:=qk o (q8 xi xF)
  have a8:w∈zm xC:=⟨zv.symm.trans o,by
   have:zv.symm i0=⟨1,by norm_num,qE 1⟩:=zv.injective (by simp[J]);simp[this,r],
   by ext p;simp[w,xC,qk,Homeomorph.trans_apply]⟩
  have ah:w∈zJ (zm (qk o (q8 T c))):=by
   have h1:=O T xi l c jg xF o r (vo.2.2 T l c)
   have heq_orb:zm (qk zv (q8 T c)) =
    zm (qk o (q8 T c)):=by
    ext q;constructor
    · rintro⟨k,s,rfl⟩
      refine⟨(o.symm.trans zv).trans k,by
       have:o.symm i0=⟨1,by norm_num,qE 1⟩:=o.injective (by simp[r]);simp[this,J,s],
       by ext p;simp[qk,Homeomorph.trans_apply]⟩
    · rintro⟨k,s,rfl⟩
      refine⟨(zv.symm.trans o).trans k,by
       have:zv.symm i0=⟨1,by norm_num,qE 1⟩:=zv.injective (by simp[J]);simp[this,r,s],
       by ext p;simp[qk,Homeomorph.trans_apply]⟩
   rwa[heq_orb] at h1
  exact⟨w,ah,a8⟩
 have E:zm xC =
  {m∈Inv | ∀x:qI,x.1≤(zs m).1→m (x,x)=x}:=by
  ext m;constructor
  · rintro⟨φ,h0,rfl⟩
    have j:=B _ (G _ jg xF) ⟨φ,h0,rfl⟩;refine⟨j,fun x hx=> ?_⟩
    let k:=zv.trans φ
    have a0:k ⟨1,by norm_num,qE 1⟩=i0:=by simp[k,J,h0]
    have s:k ⟨0,by norm_num,by norm_num⟩=zs (qk φ xC):=by
     have hz:=zj k (xV jg xF).2.2.1;have K:qk k (q8 xi xF)=qk φ xC:=by
      ext p;simp[k,xC,qk,Homeomorph.trans_apply]
     rw[K] at hz;exact(zN j.1 j.2.1).2 _ hz
    have ad:StrictAnti (fun w:qd (-1:qa) 1=>(k w).1):=by
     have aO:=zR h0 (xb h0);intro a b af;refine aO (qF.mp ?_)
     dsimp[zv];rw[xl,xl];linarith [jJ (by norm_num:(-1:qa)<1) af]
    let u:=k.symm x;have aw:0≤u.1:=by
     by_contra aK
     have:(zs (qk φ xC)).1<x.1:=by
      rw[←s,←k.apply_symm_apply x];exact ad (qF.mp (qH aK))
     exact hx.not_gt this
    have K:qk φ xC (x,x) =
     k (q8 xi xF (u,u)):=by
     simp[k,xC,qk,u]
    rw[K]
    have aN:q8 xi xF (u,u)=u:=qb (by
     simp[q8,qN,mul_self_nonneg,abs_of_nonneg aw,xi,qr ⟨aw,u.2.2⟩])
    rw[aN];exact k.apply_symm_apply x
  · rintro⟨⟨M,hc,hi⟩,ae⟩
    obtain⟨T,l,_,_,o,c,rfl⟩:=(vW M hc).mp hi
    have r:o ⟨1,by norm_num,qE 1⟩=i0:=zQ (qG o (xV l c).1) M
    have au:o ⟨0,by norm_num,by norm_num⟩ =zs (qk o (q8 T c)):=(zN M hc).2 _ (zj o (xV l c).2.2.1)
    have S:StrictAnti (fun w:qd (-1:qa) 1=>(o w).1):=by
     let χ:=zv.symm.trans o;have Q:χ i0=i0:=by
      have:zv.symm i0=⟨1,by norm_num,qE 1⟩:=zv.injective (by simp[J]);simp[χ,this,r]
     have az:=zR Q (xb Q);intro a b af;have h1:(zv b).1<(zv a).1:=by
      dsimp[zv];rw[xl,xl];linarith [jJ (by norm_num:(-1:qa)<1) af]
     simpa[χ] using az (qF.mp h1)
    have L : ∀u:qI,T (u,u)=u:=fun u=>by
     let w:qd (-1:qa) 1:=⟨u.1,by linarith [u.2.1],u.2.2⟩;have aI:(o w).1≤(zs (qk o (q8 T c))).1:=by
      rw[←au];exact S.antitone (qP.mp u.2.1)
     have h1:=ae (o w) aI;simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply] at h1
     have h2:=qq qn (o.injective h1);change qN T u.1 u.1=u.1 at h2;dsimp only[qN] at h2
     rw[qO (mul_self_nonneg u.1),zi u.2.1,zu] at h2;exact qb h2
    have ag:T=xi:=by
     ext⟨u,v⟩
     rcases qv u.1 v.1 with h|h
     · exact qq qn (xW l c (L u) (zA ⟨qE _,h⟩))
     · exact qq qn (xW l c (L v) (z1 ⟨qE _,h⟩))
    subst ag
    refine⟨zv.symm.trans o,by
     have:zv.symm i0=⟨1,by norm_num,qE 1⟩:=zv.injective (by simp[J])
     simp[this,r],?_⟩
    ext p;simp[xC,qk,Homeomorph.trans_apply]
 have W:zI (zm xC):=by
  rw[E];refine IsSeqClosed.isClosed fun seq m P X=> ?_
  have j:m∈Inv:=A.mem_of_tendsto X (xt fun n=>(P n).1);refine⟨j,fun x hx=> ?_⟩
  have a7:Tendsto (fun n=>(zs (seq n)).1) q6 (nhds (zs m).1):=qc.continuousAt.tendsto.comp
   ((jm m ⟨j.1,j.2.1⟩).tendsto.comp (xp _ X (xt fun n=>⟨(P n).1.1,(P n).1.2.1⟩)))
  rcases q3 hx with aD|ax
  · have:x=zs m:=qb aD;rw[this];exact((zN j.1 j.2.1).1 _).1
  · have aE : ∀ᶠ n in q6,seq n (x,x)=x:=
     (a7.eventually (v1 ax)).mono fun n (hn:x.1<(zs (seq n)).1)=>(P n).2 x hn.le
    exact xk ((xw (x,x)).continuousAt.tendsto.comp X)
     ((z3 (f:=q6)).congr' (aE.mono fun _ h=>h.symm))
 have U : ∀m∈Inv,zI (zm m)↔m∈zm xC:=by
  intro m M;constructor
  · intro aQ
    obtain⟨w,hw1,⟨φ,hφ0,rfl⟩⟩:=H m M;obtain⟨k,s,Y⟩:=aQ.closure_subset hw1
    refine⟨φ.trans k.symm,by
     have ab:k.symm i0=i0:=k.injective (by simp[s])
     simp[hφ0,ab],?_⟩
    have:=qq (qk k.symm) Y.symm;rw[zn] at this;rw[←this];ext p;simp[qk,Homeomorph.trans_apply]
  · rintro⟨φ,h0,rfl⟩
    have aJ:zm (qk φ xC)=zm xC:=by
     ext q;constructor
     · rintro⟨k,s,rfl⟩;exact⟨φ.trans k,by simp[h0,s],by ext p;simp[qk,Homeomorph.trans_apply]⟩
     · rintro⟨k,s,rfl⟩
       have ab:φ.symm i0=i0:=φ.injective (by simp[h0])
       exact⟨φ.symm.trans k,by simp[ab,s],
        by ext p;simp[qk,Homeomorph.trans_apply]⟩
    rw[aJ];exact W
 have a5 : ∀D∈Inv,∀C∈ISem,dist D C=1:=by
  rintro D ⟨_,_,ai⟩ C ⟨_,I⟩;apply qZ
  · exact(zc qx).mpr fun p=>by
     change |(D p).1-(C p).1| ≤ 1
     rw[jq];constructor<;>linarith [(D p).2.1,(D p).2.2,(C p).2.1,(C p).2.2]
  · have h:=qT (f:=D) (g:=C) (i1,i1)
    rw[ai,(I i1).1] at h;change |(0:qa)-1| ≤ _ at h;norm_num at h;exact h
 exact⟨A,G _ jh vG,G _ jj vH,G _ jg xF,ak,aq,ar,Z,a4,H,U,a5⟩
private def vT (a : zY 0 1 × zY 0 1) : Set (zY 0 1 × zY 0 1) :=
 {p | ∃φ:qI≃ₜqI,φ i0=i0∧qk φ a.1=p.1∧qk φ a.2=p.2}
private theorem kf :
    let SR := {p : zY 0 1 × zY 0 1 | xd p.1 p.2 i0 i1}
    let R1 := {p ∈ SR | zs p.1 = i1 ∧ p.1 (i1, i1) = i1}
    let R2 := {p ∈ SR | (zs p.1).1 < 1 ∧ p.1 (i1, i1) = i1}
    let R3 := {p ∈ SR | zs p.1 = p.1 (i1, i1) ∧ (p.1 (i1, i1)).1 < 1}
    let R4 := {p ∈ SR | (zs p.1).1 < (p.1 (i1, i1)).1 ∧ (p.1 (i1, i1)).1 < 1}
    zd (fun p : zY 0 1 × zY 0 1 => (zs p.1, p.1 (i1, i1))) SR ∧
    zJ R1 = R1 ∧
    zJ (vT (qW, ve)) = R1 ∧
    zJ (vT (qW, vu)) = R1 ∧
    zJ R2 = R1 ∪ R2 ∧
    zJ R3 = R1 ∪ R3 ∧
    zJ R4 = SR ∧
    (∃ U : Set (zY 0 1 × zY 0 1), IsOpen U ∧ R4 = SR ∩ U) ∧
    (∀ p ∈ SR, (qW, xi) ∈ zJ (vT p)) ∧
    (∀ p ∈ SR, zI (vT p) ↔ p = (qW, xi)) := by
 intro SR R1 R2 R3 R4;have X:zI SR:=jQ i0 i1
 have a6:zd (fun p:zY 0 1×zY 0 1=>zs p.1) SR:=jm.comp qD.continuousOn fun p i=>⟨i.1.1,i.1.2.1⟩
 have L:Continuous (fun p:zY 0 1×zY 0 1=>p.1 (i1,i1)):=(xw (i1,i1)).comp qD
 have O:zd (fun p:zY 0 1×zY 0 1=> (zs p.1,p.1 (i1,i1))) SR:=a6.prodMk L.continuousOn
 have o:R1={p:zY 0 1×zY 0 1|p.1=qW∧qK p.2 i1∧qA p.2 i0}:=by
  ext p;constructor
  · rintro⟨i,ag,_⟩
    obtain⟨D,A,_⟩:=vm i;have ae:D.z=i1:=((zN i.1.1 i.1.2.1).2 D.z (A▸(zO D).2.2.1)).trans ag
    refine⟨?_,i.1.2.2.1,i.2⟩
    rw[A];ext⟨x,y⟩;change q2 D x y=max x.1 y.1;exact(qj D x y).1 (ae.symm▸x.2.2) (ae.symm▸y.2.2)
  · rintro⟨A,R,T⟩
    have Y:p∈SR:=by
     have aE:=vU R T;have aN:=(zU R T).2.1
     have aO : ∀x y w:qI,p.2 (x,qW (y,w))=qW (p.2 (x,y),p.2 (x,w)):=by
      intro x y w;rcases qv y.1 w.1 with h|h
      · have G:qW (y,w)=w:=qb (qf h);rw[G];exact qb (qf (aN x y w h)).symm
      · have G:qW (y,w)=y:=qb (qm h);rw[G];exact qb (qm (aN x w y h)).symm
     have b7 : ∀x y w:qI,p.2 (qW (x,y),w)=qW (p.2 (x,w),p.2 (y,w)):=by
      intro x y w;rw[aE _ w,aO,aE w x,aE w y]
     exact⟨⟨A.symm▸xx,A.symm▸vJ,R,A.symm▸aO,A.symm▸b7⟩,T⟩
    refine⟨Y,((zN Y.1.1 Y.1.2.1).2 i1 (A.symm▸xa)).symm,
     by rw[A];exact(xa i1).1⟩
 have ap:zI R1:=by
  rw[o];exact(jn qD qe).inter (((v0 i1).preimage qz).inter ((j9 i0).preimage qz))
 have Z : ∀j:zY 0 1,vT (qW,j) =
  (fun t=>(qW,t)) '' {t | ∃φ:qI≃ₜqI,φ i1=i1∧qk φ j=t}:=by
  intro j;ext p;constructor
  · rintro⟨φ,h0,A,R⟩
    have G:=xb h0;have a7:qk φ qW=qW:=by
     have:qk φ qW∈zm qW:=⟨φ,h0,rfl⟩;rwa[va,j1] at this
    exact⟨p.2,⟨φ,G,R⟩,vP (a7.symm.trans A) rfl⟩
  · rintro⟨t,⟨φ,G,rfl⟩,rfl⟩
    have h0:φ i0=i0:=qL.injective (by
     have hh:=xb (φ:=qL.trans (φ.trans qL))
      (by simp[xR,G,xS])
     simpa[xS,xR] using hh)
    have a7:qk φ qW=qW:=by
     have:qk φ qW∈zm qW:=⟨φ,h0,rfl⟩;rwa[va,j1] at this
    exact⟨φ,h0,a7,rfl⟩
 have N : ∀S:Set (zY 0 1),zJ ((fun t:zY 0 1=>(qW,t)) '' S) =
  (fun t:zY 0 1=>(qW,t)) '' zJ S:=fun S=>by
  ext p;constructor
  · intro i
    obtain⟨seq,I,H⟩:=kU.mp i
    have A:p.1=qW:=xk (qD.continuousAt.tendsto.comp H) ((z3 (x:=qW) (f:=q6)).congr fun n=>by
     obtain⟨t,_,ht⟩:=I n;exact qq Prod.fst ht)
    have R:p.2∈zJ S:=kU.mpr ⟨fun n=>(seq n).2,fun n=>by obtain⟨t,ht,bf⟩:=I n;simpa[←bf] using ht,
     qz.continuousAt.tendsto.comp H⟩
    exact⟨p.2,R,vP A.symm rfl⟩
  · rintro⟨t,ht,rfl⟩
    obtain⟨seq,I,H⟩:=kU.mp ht
    exact kU.mpr ⟨fun n=>(qW,seq n),fun n=>⟨seq n,I n,rfl⟩,z3.prodMk_nhds H⟩
 have a3:zJ (vT (qW,ve))=R1:=by
  rw[Z,N,vo.1,o];ext p;constructor
  · rintro⟨t,ht,rfl⟩;exact⟨rfl,ht⟩
  · rintro⟨A,ht⟩;exact⟨p.2,ht,vP A.symm rfl⟩
 have a1:zJ (vT (qW,vu))=R1:=by
  rw[Z,N,vo.2.1,o];ext p;constructor
  · rintro⟨t,ht,rfl⟩;exact⟨rfl,ht⟩
  · rintro⟨A,ht⟩;exact⟨p.2,ht,vP A.symm rfl⟩
 have an:zI (R1∪R2):=by
  have:R1∪R2={p∈SR|p.1 (i1,i1)=i1}:=by
   ext p;constructor
   · rintro (⟨i,_,he⟩|⟨i,_,he⟩)<;>exact⟨i,he⟩
   · rintro⟨i,he⟩
     rcases q3 (zs p.1).2.2 with G|ad
     · exact zA ⟨i,qb G,he⟩
     · exact z1 ⟨i,ad,he⟩
  rw[this];exact X.inter (jn L qe)
 have am:zI (R1∪R3):=by
  have:R1∪R3={p∈SR|zs p.1=p.1 (i1,i1)}:=by
   ext p;change (p∈R1∨p∈R3)↔(p∈SR∧zs p.1=p.1 (i1,i1));constructor
   · rintro (⟨i,T,he⟩|⟨i,hze,_⟩)
     · exact⟨i,T.trans he.symm⟩
     · exact⟨i,hze⟩
   · rintro⟨i,hze⟩
     rcases q3 (p.1 (i1,i1)).2.2 with G|ad
     · exact zA ⟨i,hze.trans (qb G),qb G⟩
     · exact z1 ⟨i,hze,ad⟩
  rw[this];refine IsSeqClosed.isClosed fun seq p I H=> ?_
  have i:p∈SR:=X.mem_of_tendsto H (xt fun n=>(I n).1)
  refine⟨i,xk ?_ (L.continuousAt.tendsto.comp H)⟩
  exact((a6 p i).tendsto.comp (xp _ H (xt fun n=>(I n).1))).congr fun n=>(I n).2
 have J : ∀(M:Bool) (p:zY 0 1×zY 0 1),p∈R1 →∀P>0,∃q:zY 0 1×zY 0 1,
  (if M then q∈R2 else q∈R3)∧dist q p<P:=by
  intro M p i P W;obtain⟨A,R,T⟩:=(Set.ext_iff.mp o p).mp i
  obtain⟨δ,az,aT⟩:=Metric.uniformContinuous_iff.mp
   (CompactSpace.uniformContinuous_of_continuous p.2.continuous) (P/2) (x4 W)
  let m:=min (1/2) (min (P/3) (δ/2));have k:0<m:=vA (by norm_num) (vA (by linarith) (x4 az))
  have bk:m≤P/3:=(qR _ _).trans (ql _ _);let s:=1-m
  have d:0<s:=by dsimp[s];linarith [ql (1/2) (min (P/3) (δ/2))]
  have K:s<1:=by dsimp[s];linarith
  let h:=zg d
  let D:jf:=
   { z:=⟨s,d.le,K.le⟩
     e:=if M then i1 else ⟨s,d.le,K.le⟩
     hz_pos:=d
     hze:=by split_ifs<;>[exact K.le;exact qE s]
     theta:=(vS s s d (qE s) K.le).theta
     htheta_anti:=(vS s s d (qE s) K.le).htheta_anti
     htheta_zero:=(vS s s d (qE s) K.le).htheta_zero
     htheta_z:=(vS s s d (qE s) K.le).htheta_z
     tSub:=qk h.symm p.2
     htSub_mon:=by
       have:h.symm i1=⟨s,d.le,qE s⟩:=h.injective (by rw[h.apply_symm_apply];exact(z9 d).symm)
       rw[←this];exact qG h.symm R
     htSub_abs:=by
       have:h.symm i0=⟨0,qE 0,d.le⟩:=h.injective (by rw[h.apply_symm_apply];exact(xg d).symm)
       rw[←this];exact zj h.symm T}
  obtain⟨Y,_,ae,ah,_,_⟩:=zO D;have a9:zs (vn D)=D.z:=((zN Y.1.1 Y.1.2.1).2 D.z ae).symm
  have aV:if M then (vn D,vh D)∈R2 else (vn D,vh D)∈R3:=by
   cases M
   · simp only[Bool.false_eq_true,↓reduceIte];exact⟨Y,a9.trans ah.symm,by rw[ah];exact K⟩
   · simp only[↓reduceIte];exact⟨Y,by rw[a9];exact K,ah⟩
  have aj:dist (vn D) p.1<P:=by
   rw[A];refine jE ((zc k.le).mpr fun⟨x,y⟩=> ?_)
    (by linarith)
   change |q2 D x y-max x.1 y.1| ≤ m;by_cases c:x.1≤s∧y.1≤s
   · rw[(qj D x y).1 c.1 c.2,xP,x5];exact k.le
   · have aQ:s≤q2 D x y:=by
      rcases qv x.1 s with F|F
      · have C:s≤y.1:=q9 fun C=>c ⟨F,C.le⟩;rw[(qj D x y).2.1 F C];exact ze C (D.theta _).2.1
      · rcases qv y.1 s with C|C
        · rw[(qj D x y).2.2.1 F C];exact ze F (D.theta _).2.1
        · rw[(qj D x y).2.2.2 F C];exact ze D.hze (ze F C)
     have aM:s≤max x.1 y.1:=by
      by_cases F:x.1≤s
      · exact(v8 fun C=>c ⟨F,C⟩).trans (zT _ _)
      · exact(v8 F).trans (qp _ _)
     have bn:q2 D x y≤1:=(vn D (x,y)).2.2;have bp:max x.1 y.1≤1:=q4 x.2.2 y.2.2
     change 1-m≤_ at aQ;change 1-m≤_ at aM;rw[jq];constructor<;>linarith
  have ai:dist (vh D) p.2<P:=by
   refine jE ((zc (by linarith:0≤m+P/2)).mpr
    fun⟨x,y⟩=> ?_) (by linarith)
   change |(if x.1≤s∧y.1≤s then (D.tSub (xc D.z x.1,xc D.z y.1)).1
    else min x.1 y.1)-(p.2 (x,y)).1| ≤ m+P/2
   split_ifs with c
   · have hv:(D.tSub (xc D.z x.1,xc D.z y.1)).1 =
      s*(p.2 (h ⟨x.1,x.2.1,c.1⟩,h ⟨y.1,y.2.1,c.2⟩)).1:=by
      rw[qC D.z c.1,qC D.z c.2];simp[D,qk,h,zg]
     rw[hv];have Q:dist (h ⟨x.1,x.2.1,c.1⟩,h ⟨y.1,y.2.1,c.2⟩) (x,y) < δ:=by
      have G : ∀u:qI,(hu:u.1≤s) → |(h ⟨u.1,u.2.1,hu⟩).1-u.1| < δ:=by
       intro u hu
       have be:(h ⟨u.1,u.2.1,hu⟩).1=u.1/s:=by dsimp[h,zg];ring
       have b8:u.1/s-u.1=(u.1/s)*m:=by have bl:s≠0:=d.ne';field_simp;dsimp[s];ring
       rw[be,b8,zi (zk (qV u.2.1 d.le) k.le)]
       exact(zE k.le ((zW d).mpr hu)).trans_lt (((qR _ _).trans (qR _ _)).trans_lt (kQ az))
      exact max_lt (G x c.1) (G y c.2)
     have G : |(p.2 (h ⟨x.1,x.2.1,c.1⟩,h ⟨y.1,y.2.1,c.2⟩)).1-(p.2 (x,y)).1| <P/2:=aT Q
     set w:=(p.2 (h ⟨x.1,x.2.1,c.1⟩,h ⟨y.1,y.2.1,c.2⟩)).1
     have h2 : |s*w-w| ≤ m:=by
      have:s*w-w = -(m*w):=by dsimp[s];ring
      rw[this,abs_neg,zi (zk k.le (p.2 _).2.1)];exact zr k.le (p.2 _).2.2
     have bm:=jr.mp G;have bo:=jq.mp h2;rw[jq];constructor<;>linarith
   · have a8 : ∀a b:qI,s≤a.1 → |b.1-(p.2 (a,b)).1| ≤ P/2:=fun a b A=>by
      have Q:dist (i1,b) (a,b) < δ:=max_lt
       (by change |1-a.1| < δ;rw[zi (zo.mpr a.2.2)]
           have:1-a.1≤m:=by dsimp[s] at A;linarith
           exact this.trans_lt (((qR _ _).trans (qR _ _)).trans_lt (kQ az)))
       (by simp[az])
      have:=aT Q;rw[(R.2 b).1] at this;exact this.le
     rcases qv x.1 y.1 with a2|a0
     · have C:s≤y.1:=q9 fun C=>c ⟨a2.trans C.le,C.le⟩
       rw[qo a2,vU R T x y];exact(a8 y x C).trans (by linarith)
     · have F:s≤x.1:=q9 fun F=>c ⟨F.le,a0.trans F.le⟩;rw[qh a0];exact(a8 x y F).trans (by linarith)
  exact⟨(vn D,vh D),aV,max_lt aj ai⟩
 have aa:zJ R2=R1∪R2:=Subset.antisymm (an.closure_subset_iff.mpr Set.subset_union_right) (by
  rintro p (i|i)
  · exact zb.mpr fun P W=>by obtain⟨q,hq,hd⟩:=J true p i P W;exact⟨q,hq,by rwa[j2]⟩
  · exact subset_closure i)
 have ay:zJ R3=R1∪R3:=Subset.antisymm (am.closure_subset_iff.mpr Set.subset_union_right) (by
  rintro p (i|i)
  · exact zb.mpr fun P W=>by obtain⟨q,hq,hd⟩:=J false p i P W;exact⟨q,hq,by rwa[j2]⟩
  · exact subset_closure i)
 have au:zJ R4=SR:=Subset.antisymm (X.closure_subset_iff.mpr fun _ h=>h.1) (fun p i=>by
  obtain⟨D,A,R⟩:=vm i;have ae:zs p.1=D.z:=((zN i.1.1 i.1.2.1).2 D.z (A▸(zO D).2.2.1)).symm
  have ah:p.1 (i1,i1)=D.e:=A▸(zO D).2.2.2.1
  have al : ∀(q:zY 0 1×zY 0 1) (B:jf),q.1=vn B→q.2=vh B→B.z.1<1→q∈zJ R4:=
   fun q B ax aI ag=>zb.mpr fun m k=>by
    obtain⟨e',he1,he2,hed⟩ : ∃e' : qa,B.z.1<e'∧e'<1 ∧ |e'-B.e.1| < m:=by
     rcases q3 B.e.2.2 with G|ad
     · refine⟨max ((B.z.1+1)/2) (1-m/2),lt_of_lt_of_le (by linarith) (qp _ _),
        max_lt (by linarith) (by linarith),?_⟩
       have bq:max ((B.z.1+1)/2) (1-m/2)<1:=max_lt (by linarith) (by linarith)
       rw[G,abs_sub_comm,zi (by linarith)];linarith [zT ((B.z.1+1)/2) (1-m/2)]
     · refine⟨min ((B.e.1+1)/2) (B.e.1+m/2),vA (by linarith [B.hze]) (by linarith [B.hze]),
        (ql _ _).trans_lt (by linarith),?_⟩
       rw[zi (by linarith [vA (by linarith:B.e.1<(B.e.1+1)/2) (by linarith:B.e.1<B.e.1+m/2)])]
       linarith [qR ((B.e.1+1)/2) (B.e.1+m/2)]
    let D' : jf:={ B with e:=⟨e',(B.hz_pos.trans he1).le,he2.le⟩,hze:=he1.le}
    obtain⟨ak,_,aJ,aD,_,_⟩:=zO D'
    refine⟨(vn D',vh D'),⟨ak,
     by rw[((zN ak.1.1 ak.1.2.1).2 D'.z aJ).symm,aD];exact he1,
     by rw[aD];exact he2⟩,?_⟩
    have aj:dist (vn D') (vn B) ≤ |e'-B.e.1| :=
     (zc (xU _)).mpr fun⟨x,y⟩=>by
      change |q2 D' x y-q2 B x y| ≤ |e'-B.e.1|
      dsimp[q2,D'];split_ifs
      · simp
      · simp
      · simp
      · cases min_cases e' (min x.1 y.1)<;>cases min_cases B.e.1 (min x.1 y.1) <;>
         cases abs_cases (e'-B.e.1)<;>rw[jq]<;>constructor<;>linarith
    rw[Prod.dist_eq,ax,aI,show vh D'=vh B from rfl,dist_self,qm xB,j2];exact aj.trans_lt hed
  rcases q3 D.z.2.2 with ag|ao
  · have bc:p∈zJ R2:=by
     rw[aa];exact zA ⟨i,ae.trans (qb ag),
      ah.trans (qb (qZ D.e.2.2 (by have h:=D.hze;rw[ag] at h;exact h)))⟩
    refine closure_minimal (fun q hq=> ?_) isClosed_closure bc
    obtain⟨B,ax,aI⟩:=vm hq.1
    exact al q B ax aI (((zN hq.1.1.1 hq.1.1.2.1).2 B.z (ax▸(zO B).2.2.1)).symm▸hq.2.1)
  · exact al p D A R ao)
 have ac : ∃U:Set (zY 0 1×zY 0 1),IsOpen U∧R4=SR∩U:=by
  let V:Set (qI×qI):={q|q.1.1<q.2.1∧q.2.1<1}
  have bh:IsOpen V:=(isOpen_lt (qc.comp qD) (qc.comp qz)).inter
   (isOpen_lt (qc.comp qz) (qe:Continuous fun _:qI×qI=>(1:qa)))
  obtain⟨U,b6,aP⟩:=continuousOn_iff'.mp O V bh;refine⟨U,b6,Set.ext fun q=> ?_⟩
  have hq:=Set.ext_iff.mp aP q
  exact⟨fun h=>⟨h.1,(hq.mp ⟨h.2,h.1⟩).1⟩,fun h=>⟨h.1,(hq.mpr ⟨h.2,h.1⟩).1⟩⟩
 have E:vT (qW,xi)={(qW,xi)}:=by
  ext p;constructor
  · rintro⟨φ,h0,A,R⟩
    have G:=xb h0;have a7:qk φ qW=qW:=by
     have:qk φ qW∈zm qW:=⟨φ,h0,rfl⟩;rwa[va,j1] at this
    have aG:qk φ xi=xi:=by
     have ba:zV φ:=zR h0 G
     have aX:Monotone φ.symm:=fun a b aF=> q9 fun b2=>aF.not_gt (by simpa using ba b2)
     ext⟨u,v⟩;change (φ (min (φ.symm u) (φ.symm v))).1=(min u v).1;rcases qv u v with aW|aL
     · rw[qo (aX aW),φ.apply_symm_apply,qo aW]
     · rw[qh (aX aL),φ.apply_symm_apply,qh aL]
    exact vP (A.symm.trans a7) (R.symm.trans aG)
  · rintro rfl;exact⟨Homeomorph.refl qI,rfl,by ext;simp[qk],by ext;simp[qk]⟩
 have l : ∀p∈SR,(qW,xi)∈zJ (vT p):=by
  intro p i;obtain⟨D,A,R⟩:=vm i;rw[zb];intro P W;rcases q3 D.z.2.2 with ag|ao
  · have bd:p.1=qW:=by
     rw[A];ext⟨x,y⟩;change q2 D x y=max x.1 y.1
     exact(qj D x y).1 (by linarith [x.2.2]) (by linarith [y.2.2])
    obtain⟨_,⟨φ,G,rfl⟩,ai⟩:=zb.mp (vo.2.2 p.2 i.1.2.2.1 i.2) P W
    have h0:φ i0=i0:=qL.injective (by
     have hh:=xb (φ:=qL.trans (φ.trans qL))
      (by simp[xR,G,xS])
     simpa[xS,xR] using hh)
    have a7:qk φ p.1=qW:=by
     rw[bd];have:qk φ qW∈zm qW:=⟨φ,h0,rfl⟩;rwa[va,j1] at this
    exact⟨(qW,qk φ p.2),⟨φ,h0,a7,rfl⟩,
     by rw[Prod.dist_eq,dist_self,qf xB];exact ai⟩
  · let m:=min (1/2) (P/2)
    have k:0<m:=vA (by norm_num) (x4 W);let s:=1-m
    have d:0<s:=by dsimp[s];linarith [ql (1/2) (P/2)]
    have K:s<1:=by dsimp[s];linarith
    let T:=zg D.hz_pos;let j:=qk T D.tSub;have aq:qK j i1:=z9 D.hz_pos▸qG T D.htSub_mon
    have av:qA j i0:=xg D.hz_pos▸zj T D.htSub_abs
    obtain⟨_,⟨ψ,hψ1,rfl⟩,hdψ⟩:=zb.mp (vo.2.2 j aq av) m k
    have aC:ψ i0=i0:=qL.injective (by
     have hh:=xb (φ:=qL.trans (ψ.trans qL))
      (by simp[xR,hψ1,xS])
     simpa[xS,xR] using hh)
    have aY:=zR aC hψ1;have a5:0<1-D.z.1:=zH.mpr ao
    let f (x:qI):qI:=if hxz:x.1≤D.z.1 then
     ⟨s*(ψ (qg (x.1/D.z.1))).1,zk d.le (ψ _).2.1,(zr d.le (ψ _).2.2).trans K.le⟩
     else
      ⟨s+m*((x.1-D.z.1)/(1-D.z.1)),vy d.le (zk k.le (qV (by linarith) a5.le)),
       by
        have:m*((x.1-D.z.1)/(1-D.z.1))≤m:=zr k.le ((zW a5).mpr (by linarith [x.2.2]))
        dsimp[s];linarith⟩
    have aR:qg 0=i0:=qb (by simp[qg,i0]);have aB:qg 1=i1:=qb (by simp[qg,i1])
    have b4:Continuous f:=by
     have aU : ∀x:qI,(f x).1=if x.1≤D.z.1 then s*(ψ (qg (x.1/D.z.1))).1
      else s+m*((x.1-D.z.1)/(1-D.z.1)):=fun x=>by dsimp[f];split_ifs<;>rfl
     refine qi (Continuous.congr (kO (qe.mul (qc.comp (ψ.continuous.comp
      (qU.comp (qc.div_const D.z.1)))))
      (qe.add (qe.mul ((qc.sub qe).div_const _)))
      qc qe fun x F=>by
       change s*(ψ (qg (x.1/D.z.1))).1=s+m*((x.1-D.z.1)/(1-D.z.1))
       rw[F,kH D.hz_pos.ne',aB,hψ1,xP,zero_div]
       change s*1=s+m*0;ring) fun x=>(aU x).symm) _
    have a4:zV (fun x:qI=>(f x).1):=fun a b aF=>by
     have ad:a.1<b.1:=qF.mpr aF;dsimp[f];split_ifs with G h2 h2
     · refine kk (aY (qF.mp ?_)) d
       rw[qr ⟨qV a.2.1 D.hz_pos.le,(zW D.hz_pos).mpr G⟩,
        qr ⟨qV b.2.1 D.hz_pos.le,(zW D.hz_pos).mpr h2⟩]
       exact vz ad D.hz_pos
     · have:s*(ψ (qg (a.1/D.z.1))).1≤s:=zr d.le (ψ _).2.2
       have bj:0<m*((b.1-D.z.1)/(1-D.z.1)):=mul_pos k (k0 (by linarith) a5);linarith
     · linarith
     · linarith [kk (vz (show a.1-D.z.1<b.1-D.z.1 by linarith) a5) k]
    have aS:f i0=i0:=qb (by
     dsimp only[f];rw[jA (by change (0:qa)≤D.z.1;exact D.hz_pos.le)]
     change s*(ψ (qg (0/D.z.1))).1=0;rw[zero_div,aR,aC];change s*0=0;ring)
    have b9:f i1=i1:=qb (by
     dsimp only[f];rw[dif_neg (by change ¬(1:qa)≤D.z.1;linarith)]
     change s+m*((1-D.z.1)/(1-D.z.1))=1;rw[kH a5.ne'];dsimp[s];ring)
    let r:=v6 f b4 a4 aS b9;have aw : ∀x,r x=f x:=fun _=>rfl;have aH:(f D.z).1=s:=by
     dsimp only[f];rw[jA (qE _),kH D.hz_pos.ne',aB,hψ1];change s*1=s;ring
    have aj:dist (qW:zY 0 1) (qk r p.1)≤m:=
     (zc k.le).mpr fun⟨u,v⟩=>by
      obtain⟨x,rfl⟩ : ∃x,r x=u:=⟨r.symm u,r.apply_symm_apply u⟩
      obtain⟨y,rfl⟩ : ∃y,r y=v:=⟨r.symm v,r.apply_symm_apply v⟩;rw[A]
      have hR:(qk r (vn D) (r x,r y)).1=(f (vn D (x,y))).1:=by
       simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];rfl
      change |max (r x).1 (r y).1-(qk r (vn D) (r x,r y)).1| ≤ m;rw[hR,aw,aw]
      by_cases c:x.1≤D.z.1∧y.1≤D.z.1
      · rcases qv x.1 y.1 with a2|a0
        · have:vn D (x,y)=y:=qb
           (((qj D x y).1 c.1 c.2).trans (qf a2))
          rw[this,qf (a4.monotone (qP.mp a2)),xP,x5];exact k.le
        · have:vn D (x,y)=x:=qb
           (((qj D x y).1 c.1 c.2).trans (qm a0))
          rw[this,qm (a4.monotone (qP.mp a0)),xP,x5];exact k.le
      · have ar:D.z.1≤(vn D (x,y)).1:=by
         change D.z.1≤q2 D x y;rcases qv x.1 D.z.1 with F|F
         · have C:D.z.1≤y.1:=q9 fun C=>c ⟨F,C.le⟩;rw[(qj D x y).2.1 F C];exact ze C (D.theta _).2.1
         · rcases qv y.1 D.z.1 with C|C
           · rw[(qj D x y).2.2.1 F C];exact ze F (D.theta _).2.1
           · rw[(qj D x y).2.2.2 F C];exact ze D.hze (ze F C)
        have G:s≤(f (vn D (x,y))).1:=aH▸a4.monotone (qP.mp ar);have h2:s≤max (f x).1 (f y).1:=by
         by_cases F:x.1≤D.z.1
         · have C:D.z.1≤y.1:=q9 fun C=>c ⟨F,C.le⟩;exact(aH▸a4.monotone (qP.mp C)).trans (zT _ _)
         · exact(aH▸a4.monotone (qP.mp (v8 F))).trans
            (qp _ _)
        rw[jq];dsimp[s] at G h2;constructor<;>linarith [(f (vn D (x,y))).2.2,q4 (f x).2.2 (f y).2.2]
    have ai:dist (xi:zY 0 1) (qk r p.2)≤m:=
     (zc k.le).mpr fun⟨u,v⟩=>by
      obtain⟨x,rfl⟩ : ∃x,r x=u:=⟨r.symm u,r.apply_symm_apply u⟩
      obtain⟨y,rfl⟩ : ∃y,r y=v:=⟨r.symm v,r.apply_symm_apply v⟩;rw[R]
      have hR:(qk r (vh D) (r x,r y)).1=(f (vh D (x,y))).1:=by
       simp only[qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];rfl
      change |min (r x).1 (r y).1-(qk r (vh D) (r x,r y)).1| ≤ m;rw[hR,aw,aw]
      by_cases c:x.1≤D.z.1∧y.1≤D.z.1
      · have ab:(vh D (x,y)).1≤D.z.1:=by
         dsimp[vh];rw[qO c];exact(D.tSub _).2.2
        have aA:qg ((vh D (x,y)).1/D.z.1) =
         j (qg (x.1/D.z.1),qg (y.1/D.z.1)):=by
         have b5:qg (x.1/D.z.1)=T ⟨x.1,x.2.1,c.1⟩:=qb (by
          rw[qr ⟨qV x.2.1 D.hz_pos.le,(zW D.hz_pos).mpr c.1⟩]
          dsimp[T,zg];ring)
         have b1:qg (y.1/D.z.1)=T ⟨y.1,y.2.1,c.2⟩:=qb (by
          rw[qr ⟨qV y.2.1 D.hz_pos.le,(zW D.hz_pos).mpr c.2⟩]
          dsimp[T,zg];ring)
         rw[b5,b1];apply qb
         rw[qr ⟨qV (vh D (x,y)).2.1 D.hz_pos.le,(zW D.hz_pos).mpr ab⟩]
         have bg:(j (T ⟨x.1,x.2.1,c.1⟩,T ⟨y.1,y.2.1,c.2⟩)).1 =
          (D.tSub (⟨x.1,x.2.1,c.1⟩,⟨y.1,y.2.1,c.2⟩)).1/D.z.1:=by
          simp only[j,qk,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply];dsimp[T,zg];ring
         have b3:(vh D (x,y)).1 =
          (D.tSub (⟨x.1,x.2.1,c.1⟩,⟨y.1,y.2.1,c.2⟩)).1:=by
          dsimp only[vh,ContinuousMap.coe_mk];rw[qO c,qC D.z c.1,qC D.z c.2]
         exact(qq (· / D.z.1) b3).trans bg.symm
        let a:=ψ (qg (x.1/D.z.1));let b:=ψ (qg (y.1/D.z.1))
        have aZ:(f x).1=s*a.1:=by dsimp only[f];rw[jA c.1]
        have bb:(f y).1=s*b.1:=by dsimp only[f];rw[jA c.2]
        have b0:(f (vh D (x,y))).1=s*(qk ψ j (a,b)).1:=by
         dsimp only[f];rw[jA ab,aA];simp[a,b,qk]
        have aG:min (s*a.1) (s*b.1)=s*min a.1 b.1:=by
         rcases qv a.1 b.1 with h'|h'
         · rw[qo h',qo (zZ h' d.le)]
         · rw[qh h',qh (zZ h' d.le)]
        rw[aZ,bb,b0,aG,show s*min a.1 b.1-s*(qk ψ j (a,b)).1 =
         s*(min a.1 b.1-(qk ψ j (a,b)).1) by ring,abs_mul,jl d]
        exact(zE (xU _) K.le).trans ((qT (f:=xi) (g:=qk ψ j) (a,b)).trans hdψ.le)
      · rcases qv x.1 y.1 with a2|a0
        · have:vh D (x,y)=x:=qb (by
           dsimp[vh];rw[zL c];exact qo a2)
          rw[this,qo (a4.monotone (qP.mp a2)),xP,x5];exact k.le
        · have:vh D (x,y)=y:=qb (by
           dsimp[vh];rw[zL c];exact qh a0)
          rw[this,qh (a4.monotone (qP.mp a0)),xP,x5];exact k.le
    refine⟨(qk r p.1,qk r p.2),⟨r,aS,rfl,rfl⟩,(q4 aj ai).trans_lt (((qR _ _)).trans_lt (kQ W))⟩
 have af : ∀p∈SR,zI (vT p)↔p=(qW,xi):=by
  intro p i;refine⟨fun bi=> ?_,fun h=>by
   rw[h,E];exact xT⟩
  obtain⟨φ,h0,A,R⟩:=bi.closure_subset (l p i);have d:φ.symm i0=i0:=φ.injective (by simp[h0])
  have aK:p∈vT (qW,xi):=⟨φ.symm,d,by rw[←A,zn],by rw[←R,zn]⟩;rwa[E,j1] at aK
 exact⟨O,ap.closure_eq,a3,a1,aa,ay,au,ac,l,af⟩
end

@[expose] public section

namespace Mathoverflow426602

/-- The space of continuous binary operations on the closed real interval `[a, b]`, endowed with
the compact-open (equivalently uniform supremum-metric) topology. -/
abbrev IntervalOp (a b : ℝ) : Type := C(Set.Icc a b × Set.Icc a b, Set.Icc a b)

/-- A continuous binary operation `m` on `[a, b]` is a topological monoid structure with
two-sided identity `u` if it is associative and `u` acts as a left and right unit. -/
def IsIntervalMonoid {a b : ℝ} (m : IntervalOp a b) (u : Set.Icc a b) : Prop :=
  (∀ x y z : Set.Icc a b, m (m (x, y), z) = m (x, m (y, z))) ∧
  ∀ x : Set.Icc a b, m (u, x) = x ∧ m (x, u) = x

/-- Commutativity predicate `m (x, y) = m (y, x)` for a continuous binary operation on `[a, b]`. -/
def IsCommutativeOp {a b : ℝ} (m : IntervalOp a b) : Prop :=
  ∀ x y : Set.Icc a b, m (x, y) = m (y, x)

/-- Two-sided absorbing-element predicate `m (z, x) = z` and `m (x, z) = z` on `[a, b]`. -/
def IsAbsorbingElem {a b : ℝ} (m : IntervalOp a b) (z : Set.Icc a b) : Prop :=
  ∀ x : Set.Icc a b, m (z, x) = z ∧ m (x, z) = z

/-- Transport (topological conjugation) of a continuous binary operation along a homeomorphism
between closed real intervals. -/
def conjugateOp {a₁ b₁ a₂ b₂ : ℝ} (φ : Set.Icc a₁ b₁ ≃ₜ Set.Icc a₂ b₂)
    (m : IntervalOp a₁ b₁) : IntervalOp a₂ b₂ where
  toFun p := φ (m (φ.symm p.1, φ.symm p.2))
  continuous_toFun := φ.continuous.comp (m.continuous.comp
    ((φ.symm.continuous.comp continuous_fst).prodMk
     (φ.symm.continuous.comp continuous_snd)))

/-- The left endpoint `0` of the standard unit interval `[0, 1]`. -/
def unitZero : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- The right endpoint `1` of the standard unit interval `[0, 1]`. -/
def unitOne : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

/-- The subspace of all (not necessarily commutative) topological monoid operations on `[a, b]`
with prescribed two-sided identity `u`. -/
def TopMonoidWithUnit (a b : ℝ) (u : Set.Icc a b) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | IsIntervalMonoid m u}

/-- The unquotiented moduli space of all (not necessarily commutative) topological monoid
operations on `[a, b]`. -/
def TopMonoidSpace (a b : ℝ) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | ∃ u : Set.Icc a b, IsIntervalMonoid m u}

/-- The subspace of all topological commutative monoid operations on `[a, b]` with prescribed
identity `u`. -/
def TopCommMonoidWithUnit (a b : ℝ) (u : Set.Icc a b) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | IsIntervalMonoid m u ∧ IsCommutativeOp m}

/-- The unquotiented moduli space of all topological commutative monoid operations on `[a, b]`. -/
def TopCommMonoidSpace (a b : ℝ) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | ∃ u : Set.Icc a b, IsIntervalMonoid m u ∧ IsCommutativeOp m}

/-- The space of `I`-semigroups on `[0, 1]`: continuous monoid operations with identity `0` and
two-sided absorbing element `1` (with no commutativity assumed). -/
def ISemigroupSpace : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 | IsIntervalMonoid m unitZero ∧ IsAbsorbingElem m unitOne}

/-- The space of continuous triangular-norm (`t`-norm) `I`-semigroups on `[0, 1]`: continuous
monoid operations with identity `1` and two-sided absorbing element `0` (with no commutativity
assumed). -/
def TNormSpace : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 | IsIntervalMonoid m unitOne ∧ IsAbsorbingElem m unitZero}

/-- The locus of topological commutative monoids on `[0, 1]` with identity `0` whose opposite
endpoint `1` is involutive (`m (1, 1) = 0`), equivalently having a nontrivial group of units. -/
def InvolutionCommMonoidSpace : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 |
    IsIntervalMonoid m unitZero ∧ IsCommutativeOp m ∧ m (unitOne, unitOne) = unitZero}

/-- The upper-semilattice operation `(x, y) ↦ max x y` on `[a, b]`. -/
def intervalMaxOp {a b : ℝ} : IntervalOp a b where
  toFun p := ⟨max p.1.1 p.2.1, le_max_of_le_left p.1.2.1, max_le p.1.2.2 p.2.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).max
     (continuous_subtype_val.comp continuous_snd)) _

/-- The lower-semilattice operation `(x, y) ↦ min x y` on `[a, b]`. -/
def intervalMinOp {a b : ℝ} : IntervalOp a b where
  toFun p := ⟨min p.1.1 p.2.1, le_min p.1.2.1 p.2.2.1, min_le_of_left_le p.1.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).min
     (continuous_subtype_val.comp continuous_snd)) _

/-- The strict Archimedean `I`-semigroup model `(x, y) ↦ 1 - (1 - x) * (1 - y) = x + y - x * y`
on `[0, 1]` (identity `0`, absorbing element `1`), topologically conjugate to `(ℝ≥0∞, +, 0)`. -/
noncomputable def standardAddOp : IntervalOp 0 1 where
  toFun p := ⟨1 - (1 - p.1.1) * (1 - p.2.1),
    sub_nonneg.mpr (mul_le_one₀ (sub_le_self 1 p.1.2.1)
      (sub_nonneg.mpr p.2.2.2) (sub_le_self 1 p.2.2.1)),
    sub_le_self 1 (mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr p.2.2.2))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
     (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _

/-- The nilpotent Archimedean `I`-semigroup model `(x, y) ↦ min 1 (x + y)` on `[0, 1]`
(identity `0`, absorbing element `1`). -/
noncomputable def nilpotentAddOp : IntervalOp 0 1 where
  toFun p := ⟨min 1 (p.1.1 + p.2.1),
    le_min zero_le_one (add_nonneg p.1.2.1 p.2.2.1), min_le_left 1 (p.1.1 + p.2.1)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.min
    ((continuous_subtype_val.comp continuous_fst).add
     (continuous_subtype_val.comp continuous_snd))) _

/-- The strict Archimedean product `t`-norm `(x, y) ↦ x * y` on `[0, 1]` (identity `1`,
absorbing element `0`). -/
noncomputable def standardMulOp : IntervalOp 0 1 where
  toFun p := ⟨p.1.1 * p.2.1, mul_nonneg p.1.2.1 p.2.2.1, mul_le_one₀ p.1.2.2 p.2.2.1 p.2.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
     (continuous_subtype_val.comp continuous_snd)) _

/-- The nilpotent Archimedean Lukasiewicz `t`-norm `(x, y) ↦ max 0 (x + y - 1)` on `[0, 1]`
(identity `1`, absorbing element `0`). -/
noncomputable def lukasiewiczMulOp : IntervalOp 0 1 where
  toFun p := ⟨max 0 (p.1.1 + p.2.1 - 1), le_max_left 0 (p.1.1 + p.2.1 - 1),
    max_le zero_le_one (sub_le_iff_le_add.mpr (add_le_add p.1.2.2 p.2.2.2))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.max
    (((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).sub continuous_const)) _

/-- The set of real coordinates of idempotents `{r ∈ [0, 1] | m (r, r) = r}` of an operation on
`[0, 1]`. -/
def idempotentSet (m : IntervalOp 0 1) : Set ℝ :=
  {r : ℝ | ∃ hr : r ∈ Set.Icc (0 : ℝ) 1, m (⟨r, hr⟩, ⟨r, hr⟩) = ⟨r, hr⟩}

/-- Predicate stating that the open interval `(α, β)` is a connected component of `[0, 1] \ E`
for a closed set `E ⊆ [0, 1]` containing `0` and `1`. -/
def IsComplementaryGap (E : Set ℝ) (α β : ℝ) : Prop :=
  α < β ∧ α ∈ E ∧ β ∈ E ∧ ∀ r ∈ Set.Ioo α β, r ∉ E

/-- Ordinal-sum decomposition predicate for an operation `m` on `[0, 1]` with closed idempotent
set `E ⊆ [0, 1]` (`0, 1 ∈ E`) and Boolean strict/nilpotent gap labeling `isNil`: `m` reduces to
`max` across every idempotent separator, and on the closure `[α, β]` of every complementary open
interval `(α, β)` of `E` it is topologically conjugate via a strictly increasing homeomorphism
to `nilpotentAddOp` when `isNil α = true` and to `standardAddOp` when `isNil α = false`. -/
def IsOrdinalSumDecomposition (m : IntervalOp 0 1) (E : Set ℝ) (isNil : ℝ → Bool) : Prop :=
  E ⊆ Set.Icc (0 : ℝ) 1 ∧ IsClosed E ∧ (0 : ℝ) ∈ E ∧ (1 : ℝ) ∈ E ∧
  idempotentSet m = E ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, (∃ e ∈ E, min x.1 y.1 ≤ e ∧ e ≤ max x.1 y.1) →
    m (x, y) = intervalMaxOp (x, y)) ∧
  (∀ α β : ℝ, IsComplementaryGap E α β →
    (∀ x y : Set.Icc (0 : ℝ) 1, x.1 ∈ Set.Icc α β → y.1 ∈ Set.Icc α β →
      (m (x, y)).1 ∈ Set.Icc α β) ∧
    ((∃ x : Set.Icc (0 : ℝ) 1, α < x.1 ∧ x.1 < β ∧ (m (x, x)).1 = β) ↔ isNil α = true) ∧
    ∃ ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc α β,
      StrictMono (fun u : Set.Icc (0 : ℝ) 1 => (ψ u : ℝ)) ∧
      (ψ unitZero : ℝ) = α ∧ (ψ unitOne : ℝ) = β ∧
      ∀ u v : Set.Icc (0 : ℝ) 1,
        ∀ (hu : (ψ u : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hv : (ψ v : ℝ) ∈ Set.Icc (0 : ℝ) 1),
          (m (⟨(ψ u : ℝ), hu⟩, ⟨(ψ v : ℝ), hv⟩)).1 =
            (ψ ((if isNil α then nilpotentAddOp else standardAddOp) (u, v)) : ℝ))

/-- Predicate stating that `s` on `[-1, 1]` is the `ℤ/2`-signed extension
`(x, y) ↦ sgn(x * y) * T (|x|, |y|)` of a continuous `t`-norm `T` on `[0, 1]`. -/
def IsSignedTNormModel (T : IntervalOp 0 1) (s : IntervalOp (-1) 1) : Prop :=
  T ∈ TNormSpace ∧
  ∀ x y : Set.Icc (-1 : ℝ) 1,
    let ax : Set.Icc (0 : ℝ) 1 := ⟨|x.1|, abs_nonneg x.1, abs_le.mpr x.2⟩
    let ay : Set.Icc (0 : ℝ) 1 := ⟨|y.1|, abs_nonneg y.1, abs_le.mpr y.2⟩
    (0 ≤ x.1 * y.1 → (s (x, y)).1 = (T (ax, ay)).1) ∧
    (x.1 * y.1 < 0 → (s (x, y)).1 = -(T (ax, ay)).1)

/-- A pair `(add, mul)` of continuous binary operations on `[a, b]` is a non-absorbing-zero
topological bi-monoid semiring with additive identity `z` and multiplicative identity `u` if
`(add, z)` is a commutative monoid, `(mul, u)` is a (not necessarily commutative) monoid, and
`mul` distributes over `add` on both sides. -/
def IsTopBiMonoidSemiring {a b : ℝ} (add mul : IntervalOp a b) (z u : Set.Icc a b) : Prop :=
  IsIntervalMonoid add z ∧ IsCommutativeOp add ∧ IsIntervalMonoid mul u ∧
  (∀ x y w : Set.Icc a b, mul (x, add (y, w)) = add (mul (x, y), mul (x, w))) ∧
  (∀ x y w : Set.Icc a b, mul (add (x, y), w) = add (mul (x, w), mul (y, w)))

/-- A pair `(add, mul)` of continuous binary operations on `[a, b]` is a topological semiring
with additive identity `z` and multiplicative identity `u` if it is a topological bi-monoid
semiring and `z` is a two-sided multiplicative absorbing zero (`z * x = x * z = z`), with no
multiplicative commutativity assumed. -/
def IsTopSemiring {a b : ℝ} (add mul : IntervalOp a b) (z u : Set.Icc a b) : Prop :=
  IsTopBiMonoidSemiring add mul z u ∧ IsAbsorbingElem mul z

/-- The subspace of topological semiring structures on `[a, b]` with prescribed constants `(z, u)`
(no multiplicative commutativity assumed). -/
def TopSemiringWithConsts (a b : ℝ) (z u : Set.Icc a b) :
    Set (IntervalOp a b × IntervalOp a b) :=
  {p | IsTopSemiring p.1 p.2 z u}

/-- The unquotiented moduli space of all (not necessarily commutative) topological semiring
structures on `[a, b]`. -/
def TopSemiringSpace (a b : ℝ) : Set (IntervalOp a b × IntervalOp a b) :=
  {p | ∃ z u : Set.Icc a b, IsTopSemiring p.1 p.2 z u}

/-- The unquotiented moduli space of all topological commutative semiring structures on `[a, b]`. -/
def TopCommSemiringSpace (a b : ℝ) : Set (IntervalOp a b × IntervalOp a b) :=
  {p | ∃ z u : Set.Icc a b, IsTopSemiring p.1 p.2 z u ∧ IsCommutativeOp p.2}

/-- The sector of non-absorbing-zero topological bi-monoid semiring structures on `[a, b]` with
prescribed constants `(z, u)`. -/
def TopBiMonoidSemiringWithConsts (a b : ℝ) (z u : Set.Icc a b) :
    Set (IntervalOp a b × IntervalOp a b) :=
  {p | IsTopBiMonoidSemiring p.1 p.2 z u}

/-- The unquotiented moduli space of all non-absorbing-zero topological bi-monoid semiring
structures on `[a, b]`. -/
def TopBiMonoidSemiringSpace (a b : ℝ) : Set (IntervalOp a b × IntervalOp a b) :=
  {p | ∃ z u : Set.Icc a b, IsTopBiMonoidSemiring p.1 p.2 z u}

/-- Complete three-zone classifying invariant `(z, e, theta, lowerMul)` for topological semirings
on `[0, 1]` with additive zero `0` and multiplicative identity `1`: thresholds `0 < z <= e <= 1`,
a continuous antitone bridge `theta : C([0, z], [z, 1])` with `theta(0) = 1` and `theta(z) = z`,
and an arbitrary continuous `t`-norm `lowerMul` on `[0, z]` with unit `z` and zero `0`. -/
structure ThreeZoneDatum : Type where
  /-- The unique additive absorbing element `z in (0, 1]`. -/
  z : Set.Icc (0 : ℝ) 1
  /-- The upper duplication ceiling `e = 1 + 1 in [z, 1]`. -/
  e : Set.Icc (0 : ℝ) 1
  /-- Strict positivity `0 < z`. -/
  hz_pos : 0 < z.1
  /-- Threshold ordering `z <= e`. -/
  hze : z.1 ≤ e.1
  /-- Continuous antitone cross-sum bridge `theta(x) = x + 1` from `[0, z]` onto `[z, 1]`. -/
  theta : C(Set.Icc (0 : ℝ) z.1, Set.Icc z.1 1)
  /-- Antitonicity of `theta` on `[0, z]`. -/
  htheta_anti : ∀ x y : Set.Icc (0 : ℝ) z.1, x.1 ≤ y.1 → (theta y).1 ≤ (theta x).1
  /-- Left boundary condition `theta(0) = 1`. -/
  htheta_zero : (theta ⟨0, Set.left_mem_Icc.mpr z.2.1⟩).1 = 1
  /-- Right boundary condition `theta(z) = z`. -/
  htheta_z : (theta ⟨z.1, Set.right_mem_Icc.mpr z.2.1⟩).1 = z.1
  /-- Arbitrary continuous `t`-norm multiplication on the lower zone `[0, z]`. -/
  lowerMul : IntervalOp 0 z.1
  /-- Monoid laws for `lowerMul` on `[0, z]` with identity `z`. -/
  hlower_mon : IsIntervalMonoid lowerMul ⟨z.1, Set.right_mem_Icc.mpr z.2.1⟩
  /-- Two-sided absorbing zero `0` for `lowerMul` on `[0, z]`. -/
  hlower_abs : IsAbsorbingElem lowerMul ⟨0, Set.left_mem_Icc.mpr z.2.1⟩

/-- Predicate stating that `(add, mul)` on `[0, 1]` is given by the three-zone formulas attached
to a `ThreeZoneDatum` `D`: `add` equals `max` on `[0, z]^2`, `min(y, theta(x))` for
`x <= z <= y`, `min(x, theta(y))` for `y <= z <= x`, and `min(e, min(x, y))` on `[z, 1]^2`, while
`mul` equals `lowerMul` on `[0, z]^2` and `min` whenever `max(x, y) >= z`. -/
def RealizesThreeZone (D : ThreeZoneDatum) (add mul : IntervalOp 0 1) : Prop :=
  (∀ x y : Set.Icc (0 : ℝ) 1, x.1 ≤ D.z.1 → y.1 ≤ D.z.1 → (add (x, y)).1 = max x.1 y.1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, (hx : x.1 ≤ D.z.1) → D.z.1 ≤ y.1 →
    (add (x, y)).1 = min y.1 (D.theta ⟨x.1, x.2.1, hx⟩).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, D.z.1 ≤ x.1 → (hy : y.1 ≤ D.z.1) →
    (add (x, y)).1 = min x.1 (D.theta ⟨y.1, y.2.1, hy⟩).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, D.z.1 ≤ x.1 → D.z.1 ≤ y.1 →
    (add (x, y)).1 = min D.e.1 (min x.1 y.1)) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, (hx : x.1 ≤ D.z.1) → (hy : y.1 ≤ D.z.1) →
    (mul (x, y)).1 = (D.lowerMul (⟨x.1, x.2.1, hx⟩, ⟨y.1, y.2.1, hy⟩)).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, D.z.1 ≤ x.1 ∨ D.z.1 ≤ y.1 → (mul (x, y)).1 = min x.1 y.1)

/-- Regime I (`z = e = 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: tropical max-`t`-norm
semirings `(max, T)`. -/
def SemiringRegimeI : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    IsAbsorbingElem p.1 unitOne ∧ p.1 (unitOne, unitOne) = unitOne}

/-- Regime II (`0 < z < e = 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: interior-zero
additively idempotent semirings. -/
def SemiringRegimeII : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    (∃ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem p.1 z ∧ z.1 < 1) ∧
    p.1 (unitOne, unitOne) = unitOne}

/-- Regime III (`0 < z = e < 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: non-idempotent
collapsed-ceiling semirings with `1 + 1 = z < 1`. -/
def SemiringRegimeIII : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    IsAbsorbingElem p.1 (p.1 (unitOne, unitOne)) ∧ (p.1 (unitOne, unitOne)).1 < 1}

/-- Regime IV (`0 < z < e < 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: generic
non-idempotent three-zone semirings with strictly separated thresholds `0 < z < e < 1`. -/
def SemiringRegimeIV : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    (∃ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem p.1 z ∧ z.1 < (p.1 (unitOne, unitOne)).1) ∧
    (p.1 (unitOne, unitOne)).1 < 1}

/-- A subset `S` of a metric space `X` admits a 1-Lipschitz strong deformation retraction onto
`{x₀}` if `x₀ ∈ S` and there is a continuous homotopy `H : X × [0, 1] → X` on `S × [0, 1]` that
preserves `S`, collapses `S` to `x₀` at `s = 0`, equals the identity on `S` at `s = 1`, fixes
`x₀` for all `s ∈ [0, 1]`, and satisfies `dist (H (x, s)) (H (y, s)) <= dist x y` on `S`. -/
def HasNonexpansiveSDR {X : Type} [MetricSpace X] (S : Set X) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∃ H : X × Set.Icc (0 : ℝ) 1 → X,
    ContinuousOn H (S ×ˢ Set.univ) ∧
    (∀ x ∈ S, ∀ s : Set.Icc (0 : ℝ) 1, H (x, s) ∈ S) ∧
    (∀ x ∈ S, H (x, unitZero) = x₀) ∧
    (∀ x ∈ S, H (x, unitOne) = x) ∧
    (∀ s : Set.Icc (0 : ℝ) 1, H (x₀, s) = x₀) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ s : Set.Icc (0 : ℝ) 1, dist (H (x, s)) (H (y, s)) ≤ dist x y)

/-- Explicit homotopy equivalence between a topological subspace `S` and the two-point discrete
space `Bool` (`S^0`). -/
def IsHomotopyEquivBool {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ (f : C(S, Bool)) (g : C(Bool, S)) (H : C(S × Set.Icc (0 : ℝ) 1, S)),
    (∀ b : Bool, f (g b) = b) ∧
    (∀ x : S, H (x, unitZero) = g (f x)) ∧
    (∀ x : S, H (x, unitOne) = x)

/-- The topological-monoid isomorphism orbit of `m₀` inside `TopMonoidWithUnit 0 1 unitZero`. -/
def monoidIsoOrbit (m₀ : IntervalOp 0 1) : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 |
    ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, φ unitZero = unitZero ∧ conjugateOp φ m₀ = m}

/-- The topological-semiring isomorphism orbit of `p₀` inside
`TopSemiringWithConsts 0 1 unitZero unitOne`. -/
def semiringIsoOrbit (p₀ : IntervalOp 0 1 × IntervalOp 0 1) :
    Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p | ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
    φ unitZero = unitZero ∧ conjugateOp φ p₀.1 = p.1 ∧ conjugateOp φ p₀.2 = p.2}

/-- Characterization of the `σ`-power deformed addition `(x^(1/σ) + y^(1/σ))^σ` (`σ > 0`) on
`ℝ≥0∞` transported to `[0, 1]` via the order-preserving homeomorphism `x ↦ x / (1 + x)`. -/
def IsCampionPowerAdd (σ : ℝ) (m : IntervalOp 0 1) : Prop :=
  (∀ u v : Set.Icc (0 : ℝ) 1, u.1 = 1 ∨ v.1 = 1 → m (u, v) = unitOne) ∧
  (∀ u v : Set.Icc (0 : ℝ) 1, u.1 < 1 → v.1 < 1 →
    let z := ((u.1 / (1 - u.1)) ^ (1 / σ) + (v.1 / (1 - v.1)) ^ (1 / σ)) ^ σ
    (m (u, v)).1 = z / (1 + z))

private abbrev Qq := TopSemiringWithConsts
private abbrev Qr := TopBiMonoidSemiringWithConsts
private abbrev Qs := TopCommMonoidWithUnit
private abbrev Qt := TopMonoidWithUnit
private abbrev Qu {X} [MetricSpace X] := @HasNonexpansiveSDR X _
private abbrev Qv := InvolutionCommMonoidSpace
private abbrev Qw := ISemigroupSpace
private abbrev Qx {a b} := @intervalMaxOp a b
private abbrev Qy {a b} := @intervalMinOp a b
private abbrev Qz {X} [TopologicalSpace X] := @IsHomotopyEquivBool X _
private abbrev QA {a b} := @semiringIsoOrbit a b
private abbrev QB {a b} := @monoidIsoOrbit a b
private theorem Z1 {X : Type} [MetricSpace X] {S : Set X} {x₀ : X}
    (h : Qu S x₀) : IsConnected S := by
 obtain⟨c,H,Hc,Hp,H0,H1,_,_⟩:=h;refine⟨⟨x₀,c⟩,fun U V l k f hU hV=> ?_⟩
 by_contra q
 have b : ∀x∈S,¬(x∈U∧x∈V):=fun x hx h=>q ⟨x,hx,h⟩;have g : ∀x∈S,x∈U→x₀∈U:=fun x hx r=>by
  by_contra d
  have j:x₀∈V:=(f c).resolve_left d;let γ:qI→X:=fun s=>H (x,s)
  have i:Continuous γ:=Hc.comp_continuous (qe.prodMk zP) fun s=>⟨hx,trivial⟩
  obtain⟨s,_,m⟩:=isPreconnected_univ (γ ⁻¹' V) (γ ⁻¹' U) (k.preimage i) (l.preimage i)
   (fun s _=>(f (Hp x hx s)).elim z1 zA)
   ⟨unitZero,trivial,show H (x,unitZero)∈V from (H0 x hx).symm ▸ j⟩
   ⟨unitOne,trivial,show H (x,unitOne)∈U from (H1 x hx).symm ▸ r⟩
  exact b (H (x,s)) (Hp x hx s) ⟨m.2,m.1⟩
 obtain⟨u,n,o⟩:=hU;obtain⟨v,a,p⟩:=hV;have d:x₀∈U:=g u n o;let γ:qI→X:=fun s=>H (v,s)
 have i:Continuous γ:=Hc.comp_continuous (qe.prodMk zP) fun s=>⟨a,trivial⟩
 obtain⟨s,_,m⟩:=isPreconnected_univ (γ ⁻¹' U) (γ ⁻¹' V)
  (l.preimage i) (k.preimage i) (fun s _=>f (Hp v a s))
  ⟨unitZero,trivial,show H (v,unitZero)∈U from (H0 v a).symm ▸ d⟩
  ⟨unitOne,trivial,show H (v,unitOne)∈V from (H1 v a).symm ▸ p⟩
 exact b (H (v,s)) (Hp v a s) m
private theorem Z2 {X : Type} [MetricSpace X] {T A B : Set X} {a₀ b₀ : X}
    (hT : T = A ∪ B) (hAc : zI A) (hBc : zI B) (hdisj : jk A B)
    (hA : Qu A a₀) (hB : Qu B b₀) :
    Qz T := by
 subst hT;obtain⟨b,HA,HAc,HAp,HA0,HA1,_,_⟩:=hA;obtain⟨d,HB,HBc,HBp,HB0,HB1,_,_⟩:=hB
 have j:IsClopen {x : ↥(A∪B)|x.1∈A}:=⟨hAc.preimage qc,by
  have h:{x : ↥(A∪B)|x.1∈A}ᶜ = {x : ↥(A∪B)|x.1∈B}:=Set.ext fun⟨x,a⟩=>
   ⟨fun hn=>a.resolve_left hn,fun t u=>vO.mp hdisj u t⟩
  rw[←isClosed_compl_iff,h];exact hBc.preimage qc⟩
 let f:C(↥(A∪B),Bool):=
  { toFun := fun x => @ite Bool (x.1 ∈ A) (qY _) false true
    continuous_toFun:=continuous_iff_isClosed.mpr fun S _=>by
      by_cases o:false∈S<;>by_cases r:true∈S
      · convert isClosed_univ;ext x;change (@ite Bool (x.1∈A) (qY _) false true)∈S↔True
        split_ifs<;>simp[o,r]
      · convert j.1;ext x;change (@ite Bool (x.1∈A) (qY _) false true)∈S↔x.1∈A
        split_ifs with a<;>simp[a,o,r]
      · convert j.2.isClosed_compl;ext x;change (@ite Bool (x.1∈A) (qY _) false true)∈S↔x.1∉A
        split_ifs with a<;>simp[a,o,r]
      · convert isClosed_empty;ext x;change (@ite Bool (x.1∈A) (qY _) false true)∈S↔False
        split_ifs<;>simp[o,r]}
 let g:C(Bool,↥(A∪B)):=
  { toFun := fun c => if c then ⟨b₀, z1 d⟩ else ⟨a₀, zA b⟩
    continuous_toFun:=continuous_of_discreteTopology}
 let H:C(↥(A∪B)×qI,↥(A∪B)):=
  { toFun := fun p => @dite _ (p.1.1 ∈ A) (qY _)
      (fun i=>⟨HA (p.1.1,p.2),zA (HAp p.1.1 i p.2)⟩)
      (fun i=>⟨HB (p.1.1,p.2),z1 (HBp p.1.1 (p.1.2.resolve_left i) p.2)⟩)
    continuous_toFun:=zF.mpr fun p=>by
      by_cases i:p.1.1∈A
      · have n:IsOpen ({x : ↥(A∪B)|x.1∈A}×ˢ(Set.univ:Set qI)):=j.2.prod isOpen_univ
        have m:=(HAc.comp ((qc.comp qD).prodMk qz).continuousOn fun q
          hq=>⟨hq.1,trivial⟩).continuousAt (n.mem_nhds ⟨i,trivial⟩)
        rw[ContinuousAt,x1,jA i]
        refine m.tendsto.congr' (Filter.mem_of_superset (n.mem_nhds ⟨i,trivial⟩) fun q hq=> ?_)
        have s:q.1.1∈A:=hq.1;change HA (q.1.1,q.2)=(@dite (↥(A∪B)) (q.1.1∈A) (qY _) _ _).1;rw[jA s]
      · have n:IsOpen ({x : ↥(A∪B)|x.1∈A}ᶜ ×ˢ (Set.univ:Set qI)):=j.1.isOpen_compl.prod isOpen_univ
        have m:=(HBc.comp ((qc.comp qD).prodMk qz).continuousOn fun q hq=>⟨q.1.2.resolve_left
          hq.1,trivial⟩).continuousAt (n.mem_nhds ⟨i,trivial⟩)
        rw[ContinuousAt,x1,dif_neg i]
        refine m.tendsto.congr' (Filter.mem_of_superset (n.mem_nhds ⟨i,trivial⟩) fun q hq=> ?_)
        have s:q.1.1∉A:=hq.1;change HB (q.1.1,q.2)=(@dite (↥(A∪B)) (q.1.1∈A) (qY _) _ _).1
        rw[dif_neg s]}
 refine⟨f,g,H,fun c=> ?_,fun x=>qb ?_,fun x=>qb ?_⟩
 · cases c
   · change @ite Bool (a₀∈A) (qY _) false true=false;rw[qO b]
   · change @ite Bool (b₀∈A) (qY _) false true=true;rw[zL fun h=>vO.mp hdisj h d]
 · by_cases a:x.1∈A
   · have k:(H (x,unitZero)).1=HA (x.1,unitZero):=by dsimp only[H,ContinuousMap.coe_mk];rw[jA a]
     have l:f x=false:=by change @ite Bool (x.1∈A) (qY _) false true=false;rw[qO a]
     rw[k,l];exact HA0 x.1 a
   · have k:(H (x,unitZero)).1=HB (x.1,unitZero):=by
      dsimp only[H,ContinuousMap.coe_mk];rw[dif_neg a]
     have l:f x=true:=by change @ite Bool (x.1∈A) (qY _) false true=true;rw[zL a]
     rw[k,l];exact HB0 x.1 (x.2.resolve_left a)
 · by_cases a:x.1∈A
   · have k:(H (x,unitOne)).1=HA (x.1,unitOne):=by dsimp only[H,ContinuousMap.coe_mk];rw[jA a]
     rw[k];exact HA1 x.1 a
   · have k:(H (x,unitOne)).1=HB (x.1,unitOne):=by dsimp only[H,ContinuousMap.coe_mk];rw[dif_neg a]
     rw[k];exact HB1 x.1 (x.2.resolve_left a)
private theorem Z3 {a b : qa} (hab : a < b) :
    (∀ u v : zY 0 1, dist (qk (zg hab).symm u) (qk (zg hab).symm v) = (b - a) * dist u v) ∧
    qk (zg hab).symm qW = (Qx : zY a b) ∧
    qk (zg hab).symm xi = (Qy : zY a b) ∧
    qk (xN a b) (Qx : zY a b) = Qy := by
 let φ:=zg hab;have hd:0<b-a:=zH.mpr hab
 refine⟨fun u v=>qZ ((zc (zk hd.le xB)).mpr fun p=> ?_) ?_,?_,?_,?_⟩
 · change |(a+(b-a)*(u (φ p.1,φ p.2)).1)-(a+(b-a)*(v (φ p.1,φ p.2)).1)| ≤ _
   rw[show (a+(b-a)*(u (φ p.1,φ p.2)).1)-(a+(b-a)*(v (φ p.1,φ p.2)).1) =
    (b-a)*((u (φ p.1,φ p.2)).1-(v (φ p.1,φ p.2)).1) by ring,abs_mul,jl hd]
   have d : |(u (φ p.1,φ p.2)).1-(v (φ p.1,φ p.2)).1| ≤ dist u v:=qT (f:=u) (g:=v) (φ p.1,φ p.2)
   exact zZ d hd.le
 · have j:dist u v≤dist (qk φ.symm u) (qk φ.symm v)/(b-a):=
    (zc (qV xB hd.le)).mpr fun q=>by
     have h:=qT (f:=qk φ.symm u) (g:=qk φ.symm v) (φ.symm q.1,φ.symm q.2)
     have i:φ (φ.symm q.1)=q.1:=φ.apply_symm_apply q.1
     have k:φ (φ.symm q.2)=q.2:=φ.apply_symm_apply q.2
     change |(φ.symm (u (φ (φ.symm q.1),φ (φ.symm q.2)))).1-(φ.symm (v (φ (φ.symm q.1),φ (φ.symm
       q.2)))).1| ≤ _ at h
     rw[i,k] at h;change |(a+(b-a)*(u q).1)-(a+(b-a)*(v q).1)| ≤ _ at h
     rw[show (a+(b-a)*(u q).1)-(a+(b-a)*(v q).1)=(b-a)*((u q).1-(v q).1) by ring,abs_mul,jl hd] at h
     exact(le_div_iff₀ hd).mpr (by change |(u q).1-(v q).1| * (b-a)≤_;linarith)
   have l:=(le_div_iff₀ hd).mp j;linarith
 · ext p;have c:(qk φ.symm qW p).1=a+(b-a)*max ((p.1.1-a)/(b-a)) ((p.2.1-a)/(b-a)):=rfl
   change (qk φ.symm qW p).1=max p.1.1 p.2.1;rw[c];rcases qv p.1.1 p.2.1 with h|h
   · rw[qf (zf (by linarith) hd.le),qf h,mul_div_cancel₀ _ hd.ne',xK]
   · rw[qm (zf (by linarith) hd.le),qm h,mul_div_cancel₀ _ hd.ne',xK]
 · ext p;have c:(qk φ.symm xi p).1=a+(b-a)*min ((p.1.1-a)/(b-a)) ((p.2.1-a)/(b-a)):=rfl
   change (qk φ.symm xi p).1=min p.1.1 p.2.1;rw[c];rcases qv p.1.1 p.2.1 with h|h
   · rw[qo (zf (by linarith) hd.le),qo h,mul_div_cancel₀ _ hd.ne',xK]
   · rw[qh (zf (by linarith) hd.le),qh h,mul_div_cancel₀ _ hd.ne',xK]
 · ext p;change a+b-max (a+b-p.1.1) (a+b-p.2.1)=min p.1.1 p.2.1
   rcases qv p.1.1 p.2.1 with h|h
   · rw[qm (by linarith),qo h];ring
   · rw[qf (by linarith),qh h];ring

/-- Unconditional unit peripherality on `[a, b]` (`a < b`), explicit order-preserving
identifications `[a, b] ≃ₜ [0, 1]` and `ℝ≥0∞ ≃ₜ [0, 1]` (`x ↦ x / (1 + x)`), and non-existence
of continuous extensions of `((0, ∞), ·)` to `ℝ≥0∞` or of topological group and ring structures
on `[a, b]`. -/
theorem unit_peripherality_and_ennreal_obstructions {a b : ℝ} (hab : a < b) :
    (∀ m : IntervalOp a b, ∀ u : Set.Icc a b, IsIntervalMonoid m u →
      (u.1 = a ∨ u.1 = b) ∧ ∀ v : Set.Icc a b, IsIntervalMonoid m v → v = u) ∧
    (∃ φ : Set.Icc a b ≃ₜ Set.Icc (0 : ℝ) 1,
      StrictMono (fun x : Set.Icc a b => (φ x : ℝ)) ∧
      (∀ x : Set.Icc a b, x.1 = a → φ x = unitZero) ∧
      (∀ x : Set.Icc a b, x.1 = b → φ x = unitOne)) ∧
    (∃ h : ENNReal ≃ₜ Set.Icc (0 : ℝ) 1,
      StrictMono h ∧ h 0 = unitZero ∧ h ⊤ = unitOne ∧
      ∀ x : ℝ, 0 ≤ x → (h (ENNReal.ofReal x) : ℝ) = x / (1 + x)) ∧
    (¬ ∃ m : C(ENNReal × ENNReal, ENNReal),
      ∀ x y : ℝ, 0 < x → 0 < y →
        m (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y)) ∧
    (¬ ∃ m : IntervalOp a b, ∃ u : Set.Icc a b, IsIntervalMonoid m u ∧
      ∀ x : Set.Icc a b, ∃ y : Set.Icc a b, m (x, y) = u ∧ m (y, x) = u) ∧
    (¬ ∃ add mul : IntervalOp a b, ∃ z u : Set.Icc a b,
      IsTopBiMonoidSemiring add mul z u ∧
      ∀ x : Set.Icc a b, ∃ y : Set.Icc a b, add (x, y) = z) := by
 refine⟨fun m u hm=>⟨z2 hm,fun v k=>zQ k hm⟩,⟨zg hab,jJ hab,
  fun x hx=>(qq (zg hab) (qb hx)).trans (xg hab),
  fun x hx=>(qq (zg hab) (qb hx)).trans (z9 hab)⟩,
  ⟨qB,(by
  intro a b hab;by_cases g:b = ⊤
  · subst g
    have i:a ≠ ⊤ := hab.ne
    have c:(qB a).1=a.toReal/(1+a.toReal):=by dsimp[qB];rw[zL i]
    rw[c];exact(k4 (by linarith [zh (a:=a)])).mpr (by linarith)
  · have i:a ≠ ⊤ := fun h=>g (top_unique (h▸hab.le))
    have o:a.toReal<b.toReal:=ENNReal.toReal_strict_mono g hab;have p:0≤a.toReal:=zh
    have n:0≤b.toReal:=zh
    have c:(qB a).1=a.toReal/(1+a.toReal):=by dsimp[qB];rw[zL i]
    have j:(qB b).1=b.toReal/(1+b.toReal):=by dsimp[qB];rw[zL g]
    rw[c,j];rw[div_lt_div_iff₀ (by linarith) (by linarith)];linarith :
  ∀a b:vi,a<b→(qB a).1<(qB b).1),qb (by simp[qB,unitZero]),
   qb (by dsimp[qB];rfl),
   fun x hx=>by
    have k:(qB (ENNReal.ofReal x)).1=(ENNReal.ofReal x).toReal/(1+(ENNReal.ofReal x).toReal):=by
     dsimp[qB]
    rw[k,xL hx]⟩,
  v4,
  fun⟨m,u,hm,d⟩=>j5 hab m u hm d,
  fun⟨add,mul,z,u,l,f⟩=>Qa hab l f⟩

/-- Self-contained non-commutative Faucett-Mostert-Shields ordinal-sum classification and
realization of all `I`-semigroups on `[0, 1]`: automatic commutativity, monotonicity, lower bound
`max`, exact strict-or-nilpotent Archimedean gap decomposition, and realization of every closed
idempotent set `E ⊆ [0, 1]` (`0, 1 ∈ E`) with arbitrary Boolean gap labeling. -/
theorem isemigroup_ordinal_sum_classification :
    (∀ m ∈ ISemigroupSpace,
      IsCommutativeOp m ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, max x.1 y.1 ≤ (m (x, y)).1) ∧
      (∀ x y₁ y₂ : Set.Icc (0 : ℝ) 1, y₁.1 ≤ y₂.1 → (m (x, y₁)).1 ≤ (m (x, y₂)).1) ∧
      (∀ x₁ x₂ y : Set.Icc (0 : ℝ) 1, x₁.1 ≤ x₂.1 → (m (x₁, y)).1 ≤ (m (x₂, y)).1) ∧
      ∃ isNil : ℝ → Bool, IsOrdinalSumDecomposition m (idempotentSet m) isNil) ∧
    (∀ (E : Set ℝ) (isNil : ℝ → Bool),
      E ⊆ Set.Icc (0 : ℝ) 1 → IsClosed E → (0 : ℝ) ∈ E → (1 : ℝ) ∈ E →
      ∃ m ∈ ISemigroupSpace, IsOrdinalSumDecomposition m E isNil) := by
 have b : ∀m:zY 0 1,idempotentSet m=q0 m:=fun m=>by
  ext r;constructor
  · rintro⟨hr,I⟩;exact⟨hr,by rwa[qr hr]⟩
  · rintro⟨hr,I⟩;exact⟨hr,by rwa[qr hr] at I⟩
 have j:standardAddOp=za:=by ext p;dsimp[standardAddOp,za];ring
 have f : ∀m:zY 0 1,qK m i0→qA m i1 →∀(E:Set qa) (isNil:qa→Bool),q0 m=E →
  (∀d c:qa,IsComplementaryGap E d c →((∃x:qI,d<x.1∧x.1<c∧(m (x,x)).1=c)↔isNil d=true)) →
  IsOrdinalSumDecomposition m E isNil:=by
  intro m t w E isNil q T;have n:E⊆qd (0:qa) 1:=q▸fun _ h=>h.1;have A:zI E:=q▸xu m
  have W:(0:qa)∈E:=q▸q5.mpr (t.2 i0).1;have V:(1:qa)∈E:=q▸q5.mpr (w i1).1
  refine⟨n,A,W,V,(b m).trans q,fun x y ⟨e,he,K,Q⟩=> ?_,fun d c ⟨g,hα,hβ,a⟩=> ?_⟩
  · have O:e∈q0 m:=q.symm▸he
    have J:(x.1≤e∧e≤y.1)∨(y.1≤e∧e≤x.1):=by
     rcases qv x.1 y.1 with h|h
     · exact zA ⟨by rwa[qo h] at K,by rwa[qf h] at Q⟩
     · exact z1 ⟨by rwa[qh h] at K,by rwa[qm h] at Q⟩
    exact(vg t w).2.2.2.2 ⟨e,O.1⟩ x y (q5.mp O) J
  · have B:d∈q0 m:=q.symm▸hα
    have C:c∈q0 m:=q.symm▸hβ;have D : ∀r∈vF d c,r∉q0 m:=fun r hr h'=>a r hr (q▸h')
    have L : ∀x y:qI,x.1∈qd d c→y.1∈qd d c →(m (x,y)).1∈qd d c:=fun x y P hy=>
     (z6 t w B C g (⟨x.1,P⟩,⟨y.1,hy⟩)).2
    have i:=T d c ⟨g,hα,hβ,a⟩;refine⟨L,i,?_⟩
    rcases ju t w B C g D with
     ⟨N,G,s,k,o,l⟩|⟨S,G,s,k,o,l⟩
    · have Y:isNil d=false:=Bool.eq_false_iff.mpr fun ht=>by
       obtain⟨x,a3,X,R⟩:=i.mpr ht;exact(N x a3 X).ne R
      refine⟨G,s,k,o,fun u v _ _=> ?_⟩
      rw[Y,zL Bool.false_ne_true,j];have:=qq (fun op=>(op (G u,G v)).1) l.symm
      simpa[z6,qk] using this
    · have a0:isNil d=true:=i.mp S
      refine⟨G,s,k,o,fun u v _ _=> ?_⟩
      rw[a0,qO rfl];have:=qq (fun op=>(op (G u,G v)).1) l.symm
      simpa[z6,qk,nilpotentAddOp,xv] using this
 refine⟨fun m ⟨t,w⟩=> ?_,fun E isNil n A W V=> ?_⟩
 · obtain⟨hc,a1,a4,a6,_⟩:=vg t w
   let isNil (d:qa):Bool:=@ite Bool (∃c:qa,IsComplementaryGap (idempotentSet m) d c ∧
    ∃x:qI,d<x.1∧x.1<c∧(m (x,x)).1=c)
    (qY _) true false
   refine⟨hc,a1,a4,a6,isNil,f m t w (idempotentSet m) isNil (b m).symm fun d c a=> ?_⟩
   dsimp only[isNil];split_ifs with U
   · simp only[iff_true]
     obtain⟨β',H,P⟩:=U;have F:β'=c:=by
      by_contra a5
      rcases lt_or_gt_of_ne a5 with Z|a2
      · exact a.2.2.2 β' ⟨H.1,Z⟩ H.2.2.1
      · exact H.2.2.2 c ⟨a.1,a2⟩ a.2.2.1
     exact F▸P
   · simp only[iff_false];exact fun P=>U ⟨c,a,P⟩
 · obtain⟨t,_,w,q,M⟩:=vv n A W V isNil
   exact⟨ja A W V isNil,⟨t,w⟩,f _ t w E isNil q fun d c hg=>M d c hg.2.1 hg.2.2.1 hg.1 hg.2.2.2⟩

/-- Exact topological-conjugacy criterion on `ISemigroupSpace`, conjugacy of `standardAddOp` with
`(ℝ≥0∞, +, 0)`, pairwise non-conjugacy of `intervalMaxOp`, `standardAddOp`, and `nilpotentAddOp`,
and an explicit continuum family `(ℕ → Bool) → ISemigroupSpace` of pairwise non-conjugate
`I`-semigroups. -/
theorem isemigroup_conjugacy_and_continuum_classes :
    (∀ m₁ ∈ ISemigroupSpace, ∀ m₂ ∈ ISemigroupSpace,
      (∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ m₁ = m₂) ↔
      ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
        StrictMono (fun x : Set.Icc (0 : ℝ) 1 => (φ x : ℝ)) ∧
        φ unitZero = unitZero ∧ φ unitOne = unitOne ∧
        (∀ x : Set.Icc (0 : ℝ) 1, m₁ (x, x) = x ↔ m₂ (φ x, φ x) = φ x) ∧
        (∀ α β : Set.Icc (0 : ℝ) 1, α.1 < β.1 → m₁ (α, α) = α → m₁ (β, β) = β →
          (∀ x : Set.Icc (0 : ℝ) 1, α.1 < x.1 → x.1 < β.1 → m₁ (x, x) ≠ x) →
          ((∃ x : Set.Icc (0 : ℝ) 1, α.1 < x.1 ∧ x.1 < β.1 ∧ m₁ (x, x) = β) ↔
           (∃ y : Set.Icc (0 : ℝ) 1, (φ α).1 < y.1 ∧ y.1 < (φ β).1 ∧ m₂ (y, y) = φ β)))) ∧
    (∃ ψ : ENNReal ≃ₜ Set.Icc (0 : ℝ) 1,
      StrictMono ψ ∧ ψ 0 = unitZero ∧ ψ ⊤ = unitOne ∧
      ∀ a b : ENNReal, ψ (a + b) = standardAddOp (ψ a, ψ b)) ∧
    intervalMaxOp ∈ ISemigroupSpace ∧ standardAddOp ∈ ISemigroupSpace ∧
    nilpotentAddOp ∈ ISemigroupSpace ∧
    (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      conjugateOp φ intervalMaxOp = standardAddOp) ∧
    (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      conjugateOp φ intervalMaxOp = nilpotentAddOp) ∧
    (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      conjugateOp φ standardAddOp = nilpotentAddOp) ∧
    (∃ F : (ℕ → Bool) → IntervalOp 0 1,
      (∀ s : ℕ → Bool, F s ∈ ISemigroupSpace) ∧
      ∀ s₁ s₂ : ℕ → Bool,
        (∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ (F s₁) = F s₂) →
        s₁ = s₂) := by
 have c:standardAddOp=za:=by ext p;dsimp[standardAddOp,za];ring
 have D:nilpotentAddOp=xv:=rfl;have C:(Qx:zY 0 1)=qW:=rfl
 have u : ∀(φ:qI≃ₜqI) (m:zY 0 1),qk φ m=qk φ m:=fun _ _=>rfl
 refine⟨fun m₁ ⟨g,j⟩ m₂ ⟨k,i⟩=>vY g j k i,?_,⟨xx,xa⟩,c.symm▸⟨xn,xf⟩,⟨ji,v7⟩,
  by rw[c];exact vl.1,
  vl.2.1,
  by rw[c];exact vl.2.2,
  ⟨jy,fun s=>⟨(kC s).1,(kC s).2.2⟩,kg⟩⟩
 obtain⟨φ,l,q⟩:=vN;let ψ:=qB.trans φ.symm
 have E:φ i0=i0:=zQ (q▸qG φ xn) ⟨fun x y z=>by simp[x2,add_assoc],
  fun x=>by
   have:qB.symm i0=0:=qB.injective (by simp[qB,i0])
   simp[x2,this]⟩
 have K:φ i1=i1:=xb E;have n:ψ 0=unitZero:=by
  have A:qB 0=i0:=qb (by simp[qB,i0]);change φ.symm (qB 0)=i0;rw[A];exact φ.injective (by simp[E])
 have o:ψ ⊤ = unitOne:=by
  have B:qB ⊤ = i1:=qb (by dsimp[qB]);change φ.symm (qB ⊤)=i1;rw[B];exact φ.injective (by simp[K])
 refine⟨ψ,fun a b d=> ?_,n,o,fun a b=> ?_⟩
 · have he:(qB a).1<(qB b).1:=(by
   intro a b d;by_cases r:b = ⊤
   · subst r
     have t:a ≠ ⊤ := d.ne
     have f:(qB a).1=a.toReal/(1+a.toReal):=by dsimp[qB];rw[zL t]
     rw[f];exact(k4 (by linarith [zh (a:=a)])).mpr (by linarith)
   · have t:a ≠ ⊤ := fun h=>r (top_unique (h▸d.le))
     have G:a.toReal<b.toReal:=ENNReal.toReal_strict_mono r d;have H:0≤a.toReal:=zh
     have J:0≤b.toReal:=zh
     have f:(qB a).1=a.toReal/(1+a.toReal):=by dsimp[qB];rw[zL t]
     have w:(qB b).1=b.toReal/(1+b.toReal):=by dsimp[qB];rw[zL r]
     rw[f,w];rw[div_lt_div_iff₀ (by linarith) (by linarith)];linarith :
   ∀a b:vi,a<b→(qB a).1<(qB b).1) a b d
   by_contra v
   exact he.not_ge (by simpa[ψ] using l.monotone (qP.mp (q9 v)))
 · rw[c]
   have I:=qq (fun op=>φ.symm (op (qB a,qB b))) q.symm;simpa[ψ,qk,x2] using I

/-- General structure of topological commutative monoids on `[0, 1]` beyond `I`-semigroups
(unique absorbing element `z ∈ (0, 1]`, initial `I`-semigroup `[0, z]`, unit-group dichotomy
`{0}` vs `{0, 1}`, exact `ℤ/2`-signed `t`-norm classification and uniqueness of
`InvolutionCommMonoidSpace`, and non-involution interior-zero witnesses including a universally
idempotent semilattice) together with an explicit non-commutative affine topological monoid on
`[0, 1]` without two-sided absorbing element. -/
theorem commutative_monoid_extension_and_noncommutative_witness :
    (∀ m ∈ TopCommMonoidWithUnit 0 1 unitZero,
      (∃! z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m z) ∧
      (∀ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m z →
        0 < z.1 ∧
        (∀ x y : Set.Icc (0 : ℝ) 1, x.1 ≤ z.1 → y.1 ≤ z.1 →
          max x.1 y.1 ≤ (m (x, y)).1 ∧ (m (x, y)).1 ≤ z.1)) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, m (x, y) = unitZero →
        x = unitZero ∨ (x = unitOne ∧ y = unitOne ∧ m (unitOne, unitOne) = unitZero)) ∧
      (m ∈ InvolutionCommMonoidSpace ↔
        ∃ (T : IntervalOp 0 1) (s : IntervalOp (-1) 1)
          (Φ : Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1),
          IsSignedTNormModel T s ∧ conjugateOp Φ s = m)) ∧
    (∀ (T₁ T₂ : IntervalOp 0 1) (s₁ s₂ : IntervalOp (-1) 1),
      IsSignedTNormModel T₁ s₁ → IsSignedTNormModel T₂ s₂ →
      ((∃ Φ : Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1, conjugateOp Φ s₁ = s₂) ↔
       (∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ T₁ = T₂))) ∧
    (∃ m₁ m₂ : IntervalOp 0 1,
      m₁ ∈ TopCommMonoidWithUnit 0 1 unitZero ∧ m₂ ∈ TopCommMonoidWithUnit 0 1 unitZero ∧
      (∃ z₁ : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m₁ z₁ ∧
        0 < (m₁ (unitOne, unitOne)).1 ∧ (m₁ (unitOne, unitOne)).1 < z₁.1 ∧ z₁.1 < 1) ∧
      (∃ z₂ : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m₂ z₂ ∧ 0 < z₂.1 ∧ z₂.1 < 1 ∧
        (∀ x : Set.Icc (0 : ℝ) 1, m₂ (x, x) = x) ∧ m₂ (unitOne, unitOne) = unitOne)) ∧
    (∃ m : IntervalOp 0 1,
      m ∈ TopMonoidWithUnit 0 1 unitZero ∧ ¬ IsCommutativeOp m ∧
      ¬ ∃ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m z) := by
 have b : ∀(T:zY 0 1) (s:zY (-1) 1),IsSignedTNormModel T s →
  ∃a:qA T i0,s=q8 T a:=fun T s ⟨⟨_,a⟩,hs⟩=>by
  refine⟨a,?_⟩
  ext⟨x,y⟩
  change (s (x,y)).1=if 0≤x.1*y.1 then (T (qg |x.1|,qg |y.1|)).1
   else -(T (qg |x.1|,qg |y.1|)).1
  have c:qg |x.1| = ⟨|x.1|,xU x.1,jq.mpr x.2⟩:=qr ⟨xU x.1,jq.mpr x.2⟩
  have d:qg |y.1| = ⟨|y.1|,xU y.1,jq.mpr y.2⟩:=qr ⟨xU y.1,jq.mpr y.2⟩;rw[c,d];split_ifs with h
  · exact(hs x y).1 h
  · exact(hs x y).2 (qH h)
 have f : ∀(T:zY 0 1) (g:qK T i1) (a:qA T i0),IsSignedTNormModel T (q8 T a):=fun T g a=>
  ⟨⟨g,a⟩,fun x y=>by
   have c:qg |x.1| = ⟨|x.1|,xU x.1,jq.mpr x.2⟩:=qr ⟨xU x.1,jq.mpr x.2⟩
   have d:qg |y.1| = ⟨|y.1|,xU y.1,jq.mpr y.2⟩:=qr ⟨xU y.1,jq.mpr y.2⟩
   exact⟨fun h=>by
    change (if 0≤x.1*y.1 then (T (qg |x.1|,qg |y.1|)).1 else _)=_;rw[qO h,c,d],
    fun h=>by
     change (if 0≤x.1*y.1 then _ else -(T (qg |x.1|,qg |y.1|)).1)=_
     rw[zL (kr.mpr h),c,d]⟩⟩
 refine⟨fun m ⟨hm,hc⟩=>⟨xJ vt hm hc,
  fun z hz=>by
   obtain⟨q,p,l⟩:=jC hm hc hz;exact⟨q,fun x y hx hy=>⟨l x y hx hy,p x y hx hy⟩⟩,
  fun x y j=>ky hm x y ⟨j,(hc y x).trans j⟩,
  ⟨fun⟨_,_,k⟩=>by
   obtain⟨T,g,_,_,Φ,a,rfl⟩:=(vW hm hc).mp k;exact⟨T,q8 T a,Φ,f T g a,rfl⟩,
   fun⟨T,s,Φ,i,hΦ⟩=>by
    obtain⟨a,rfl⟩:=b T s i
    exact⟨hm,hc,(vW hm hc).mpr ⟨T,i.1.1,vU i.1.1 a,a,Φ,a,hΦ⟩⟩⟩⟩,
  fun T₁ T₂ s₁ s₂ h1 h2=>by
   obtain⟨o,rfl⟩:=b T₁ s₁ h1;obtain⟨n,rfl⟩:=b T₂ s₂ h2;exact jY h1.1.1 o h2.1.1 n,
  ⟨ku,xY,⟨jX.1,jX.2.1⟩,⟨jB.1,jB.2.1⟩,⟨⟨2/3,by norm_num,by norm_num⟩,jX.2.2.1,
   by rw[show unitOne=i1 from rfl,jX.2.2.2.2.2];norm_num,
   by rw[show unitOne=i1 from rfl,jX.2.2.2.2.2];norm_num,
   by norm_num⟩,
   ⟨⟨1/2,by norm_num,by norm_num⟩,jB.2.2.1,
    by norm_num,by norm_num,jB.2.2.2.1,jB.2.2.2.2⟩⟩,
  ⟨zz,jZ.1,jZ.2.1,jZ.2.2.1⟩⟩

/-- Global topology and homotopy type of the unquotiented monoid moduli spaces `TopMonoidSpace a b`
and `TopCommMonoidSpace a b` (`a < b`): closedness (hence completeness), decomposition into two
disjoint nonempty clopen connected components exchanged by a reflection isometry, 1-Lipschitz
strong contractibility of every component (preserving commutativity, `I`-semigroups, and
idempotence), homotopy equivalence to `Bool` (`S^0`), non-convexity, and a weighted-sup-isometric
topological embedding of the Hilbert cube `ℕ → [0, 1]` into `ISemigroupSpace`. -/
theorem topological_monoid_moduli_homotopy_type {a b : ℝ} (hab : a < b) :
    (∃ ea eb : Set.Icc a b, ea.1 = a ∧ eb.1 = b ∧
      IsClosed (TopMonoidSpace a b) ∧ IsClosed (TopCommMonoidSpace a b) ∧
      TopMonoidSpace a b = TopMonoidWithUnit a b ea ∪ TopMonoidWithUnit a b eb ∧
      Disjoint (TopMonoidWithUnit a b ea) (TopMonoidWithUnit a b eb) ∧
      TopCommMonoidSpace a b = TopCommMonoidWithUnit a b ea ∪ TopCommMonoidWithUnit a b eb ∧
      Disjoint (TopCommMonoidWithUnit a b ea) (TopCommMonoidWithUnit a b eb) ∧
      HasNonexpansiveSDR (TopMonoidWithUnit a b ea) intervalMaxOp ∧
      HasNonexpansiveSDR (TopMonoidWithUnit a b eb) intervalMinOp ∧
      HasNonexpansiveSDR (TopCommMonoidWithUnit a b ea) intervalMaxOp ∧
      HasNonexpansiveSDR (TopCommMonoidWithUnit a b eb) intervalMinOp ∧
      IsConnected (TopMonoidWithUnit a b ea) ∧ IsConnected (TopMonoidWithUnit a b eb) ∧
      IsConnected (TopCommMonoidWithUnit a b ea) ∧ IsConnected (TopCommMonoidWithUnit a b eb) ∧
      (∃ ρ : IntervalOp a b → IntervalOp a b, Isometry ρ ∧
        (∀ m : IntervalOp a b, ρ (ρ m) = m) ∧
        ρ '' TopMonoidWithUnit a b ea = TopMonoidWithUnit a b eb ∧
        ρ '' TopCommMonoidWithUnit a b ea = TopCommMonoidWithUnit a b eb) ∧
      IsHomotopyEquivBool (TopMonoidSpace a b) ∧
      IsHomotopyEquivBool (TopCommMonoidSpace a b)) ∧
    HasNonexpansiveSDR ISemigroupSpace intervalMaxOp ∧
    HasNonexpansiveSDR
      {m ∈ TopCommMonoidWithUnit 0 1 unitZero | ∀ x : Set.Icc (0 : ℝ) 1, m (x, x) = x}
      intervalMaxOp ∧
    (∃ m₁ ∈ ISemigroupSpace, ∃ m₂ ∈ ISemigroupSpace, ∃ mid : IntervalOp 0 1,
      (∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, (mid p).1 = ((m₁ p).1 + (m₂ p).1) / 2) ∧
      mid ∉ TopMonoidSpace 0 1) ∧
    (∃ Φ : (ℕ → Set.Icc (0 : ℝ) 1) → IntervalOp 0 1,
      (∀ t : ℕ → Set.Icc (0 : ℝ) 1, Φ t ∈ ISemigroupSpace) ∧
      Topology.IsEmbedding Φ ∧
      ∀ t₁ t₂ : ℕ → Set.Icc (0 : ℝ) 1,
        dist (Φ t₁) (Φ t₂) = ⨆ k : ℕ, |(t₁ k).1 - (t₂ k).1| / (2 : ℝ) ^ (k + 2)) := by
 let ea:qd a b:=⟨a,qE a,hab.le⟩;let eb:qd a b:=⟨b,hab.le,qE b⟩;let φ:=zg hab;have w:φ ea=i0:=xg hab
 have ag:φ eb=i1:=z9 hab
 have ac : ∀m₁ m₂:zY a b,dist (qk φ.symm (qk φ m₁)) (qk φ.symm (qk φ m₂))=dist m₁ m₂:=
  fun m₁ m₂=>by rw[zn,zn]
 have ⟨l,d,_,I⟩:=Z3 hab;obtain⟨a5,a4,Z,_,a2,Q,X,a6,a3,L⟩:=xh
 let Ha (p:zY a b×qI):zY a b:=qk φ.symm (qw (qk φ p.1) p.2);let A:=xN a b
 have V:A ea=eb:=qb (by dsimp[A,xN,ea,eb];ring)
 have Y:A eb=ea:=qb (by dsimp[A,xN,ea,eb];ring)
 have P:qk φ (Qx:zY a b)=qW:=by
  rw[←d];exact zn φ.symm qW
 have G:zd Ha (Qt a b ea×ˢSet.univ):=(xo φ.symm).comp_continuousOn
  (L.comp (((xo φ).comp qD).prodMk qz).continuousOn fun p hp=>⟨w▸qG φ hp.1,trivial⟩)
 have O : ∀m₁∈Qt a b ea,∀m₂∈Qt a b ea,
  ∀s:qI,dist (Ha (m₁,s)) (Ha (m₂,s))≤dist m₁ m₂:=fun m₁ f m₂ g s=>by
  have hd:0<b-a:=zH.mpr hab;dsimp[Ha];rw[l];have h1:=a2 _ _ (w▸qG φ f) (w▸qG φ g) s
  have h2:(b-a)*dist (qk φ m₁) (qk φ m₂)=dist m₁ m₂:=by
   rw[←l,zn,zn]
  calc (b-a)*dist (qw (qk φ m₁) s) (qw (qk φ m₂) s)
      ≤ (b-a)*(s.1*dist (qk φ m₁) (qk φ m₂)):=zZ h1 hd.le
    _≤(b-a)*dist (qk φ m₁) (qk φ m₂):=zZ (zE xB s.2.2) hd.le
    _=dist m₁ m₂:=h2
 have N:(Qx:zY a b)∈Qs a b ea:=⟨⟨fun x y z=>qb (xs x.1 y.1 z.1),
  fun x=>⟨qb (qf x.2.1),qb (qm x.2.1)⟩⟩,
  fun x y=>qb (kc x.1 y.1)⟩
 have F : ∀m∈Qt a b ea,∀s:qI,
  Ha (m,s)∈Qt a b ea:=fun m r s=>by
  have:φ.symm i0=ea:=φ.injective (by simp[w]);rw[←this];exact qG φ.symm (Q _ s (w▸qG φ r))
 have B:Qu (Qt a b ea) Qx:=⟨N.1,Ha,G,F,
  fun m _=>by dsimp only[Ha];change qk φ.symm (qw _ i0)=_;rw[a5 _,d],
  fun m r=>by dsimp only[Ha];change qk φ.symm (qw _ i1)=_;rw[a4 _ (w▸qG φ r),zn],
  fun s=>by dsimp[Ha];rw[P,Z,d],O⟩
 have o:Qu (Qs a b ea) Qx:=⟨N,Ha,G.mono (Set.prod_mono (fun _ h=>h.1) Set.Subset.rfl),
  fun m r s=>⟨F m r.1 s,xj φ.symm (X _ s (w▸qG φ r.1) (xj φ r.2))⟩,
  fun m _=>by dsimp only[Ha];change qk φ.symm (qw _ i0)=_;rw[a5 _,d],
  fun m r=>by dsimp only[Ha];change qk φ.symm (qw _ i1)=_;rw[a4 _ (w▸qG φ r.1),zn],
  fun s=>by dsimp[Ha];rw[P,Z,d],
  fun m₁ f m₂ g s=>O m₁ f.1 m₂ g.1 s⟩
 let ρ:zY a b→zY a b:=qk A;have i:Isometry ρ:=Isometry.of_dist_eq (vq a b)
 have c : ∀m,ρ (ρ m)=m:=zn A;have a1:ρ '' Qt a b ea=Qt a b eb:=by
  ext m;constructor
  · rintro⟨n,hn,rfl⟩;exact V▸qG A hn
  · intro r;exact⟨ρ m,Y▸qG A r,c m⟩
 have U:ρ '' Qs a b ea=Qs a b eb:=by
  ext m;constructor
  · rintro⟨n,⟨hn,hc⟩,rfl⟩;exact⟨V▸qG A hn,xj A hc⟩
  · rintro⟨r,hc⟩;exact⟨ρ m,⟨Y▸qG A r,xj A hc⟩,c m⟩
 have q : ∀(S:Set (zY a b)) (W:zY a b),
  Qu S W→Qu (ρ '' S) (ρ W):=by
  rintro S W ⟨aa,H,Hc,Hp,H0,H1,Hf,Hl⟩
  refine⟨⟨W,aa,rfl⟩,fun p=>ρ (H (ρ p.1,p.2)),i.continuous.comp_continuousOn
   (Hc.comp ((i.continuous.comp qD).prodMk qz).continuousOn
    fun p ⟨⟨n,hn,R⟩,_⟩=>⟨by dsimp;rw[←R,c];exact hn,trivial⟩),
   fun _ ⟨n,hn,R⟩ s=>⟨H (n,s),Hp n hn s,by dsimp only;rw[←R,c]⟩,
   fun _ ⟨n,hn,R⟩=>by dsimp only;rw[←R,c,H0 n hn],
   fun _ ⟨n,hn,R⟩=>by dsimp only;rw[←R,c,H1 n hn],
   fun s=>by dsimp only;rw[c,Hf s],
   fun _ ⟨ad,a7,h1⟩ _ ⟨ae,a8,h2⟩ s=>by
    dsimp only;rw[←h1,←h2,i.dist_eq,c,c,i.dist_eq]
    exact Hl ad a7 ae a8 s⟩
 have M:Qu (Qt a b eb) Qy:=by
  rw[←a1,←I];exact q _ _ B
 have C:Qu (Qs a b eb) Qy:=by
  rw[←U,←I];exact q _ _ o
 have v:TopMonoidSpace a b=Qt a b ea∪Qt a b eb:=by
  ext m;constructor
  · rintro⟨u,hu⟩
    rcases z2 hu with h|h
    · exact zA ((show u=ea from qb h)▸hu)
    · exact z1 ((show u=eb from qb h)▸hu)
  · rintro (h|h)<;>[exact⟨ea,h⟩;exact⟨eb,h⟩]
 have D:jk (Qt a b ea) (Qt a b eb):=vO.mpr fun _ h1 h2=>hab.ne (qq qn (zQ h1 h2))
 have j:TopCommMonoidSpace a b =
  Qs a b ea∪Qs a b eb:=by
  ext m;constructor
  · rintro⟨u,hu,hc⟩
    rcases z2 hu with h|h
    · exact zA ⟨(show u=ea from qb h)▸hu,hc⟩
    · exact z1 ⟨(show u=eb from qb h)▸hu,hc⟩
  · rintro (h|h)<;>[exact⟨ea,h⟩;exact⟨eb,h⟩]
 have E:jk (Qs a b ea) (Qs a b eb):=D.mono (fun _ h=>h.1) (fun _ h=>h.1)
 have K:zI (Qt a b ea):=v0 ea;have J:zI (Qt a b eb):=v0 eb;have T:zI (Qs a b ea):=K.inter (jU a b)
 have a0:zI (Qs a b eb):=J.inter (jU a b);obtain⟨m₁,m₂,f,_,ab,g,_,a9,af⟩:=kW
 refine⟨⟨ea,eb,rfl,rfl,v▸K.union J,j▸T.union a0,v,D,j,E,B,M,o,C,
  Z1 B,Z1 M,Z1 o,Z1 C,
  ⟨ρ,i,c,a1,U⟩,
  Z2 v K J D B M,
  Z2 j T a0 E o C⟩,
  ⟨⟨xx,xa⟩,fun p=>qw p.1 p.2,L.mono (Set.prod_mono (fun _ h=>h.1) Set.Subset.rfl),
   fun m r s=>⟨Q m s r.1,a6 m s r.1 r.2⟩,
   fun m _=>a5 m,fun m r=>a4 m r.1,Z,
   fun m₁ f m₂ g s=>(a2 m₁ m₂ f.1 g.1 s).trans (zE xB s.2.2)⟩,
  ⟨⟨⟨xx,vJ⟩,fun x=>qb (vQ x.1)⟩,fun p=>qw p.1 p.2,
   L.mono (Set.prod_mono (fun _ h=>h.1.1) Set.Subset.rfl),
   fun m r s=>⟨⟨Q m s r.1.1,X m s r.1.1 r.1.2⟩,a3 m s r.1.1 r.2⟩,
   fun m _=>a5 m,fun m r=>a4 m r.1.1,Z,
   fun m₁ f m₂ g s=>(a2 m₁ m₂ f.1.1 g.1.1 s).trans (zE xB s.2.2)⟩,
  ⟨m₁,⟨f,ab⟩,m₂,⟨g,a9⟩,
   { toFun := fun p => ⟨((m₁ p).1 + (m₂ p).1) / 2,
       by linarith [(m₁ p).2.1,(m₂ p).2.1],by linarith [(m₁ p).2.2,(m₂ p).2.2]⟩
     continuous_toFun:=qi
       (((qc.comp m₁.continuous).add (qc.comp m₂.continuous)).div_const 2) _},
   fun _=>rfl,af⟩,
  ⟨zS,fun t=>⟨(vM.1 t).1,(vM.1 t).2.2⟩,vM.2.2,vM.2.1⟩⟩

/-- Antipodal separation of additive zero and multiplicative unit and unconditional automatic
multiplicative commutativity of every topological semiring on `[a, b]` (`a < b`, hence
`TopSemiringSpace a b = TopCommSemiringSpace a b`), together with non-extendability of the
standard and `σ`-power semirings on `[0, ∞)` to `ℝ≥0∞`. -/
theorem topological_semiring_antipodal_and_automatic_commutativity {a b : ℝ} (hab : a < b) :
    (∀ add mul : IntervalOp a b, ∀ z u : Set.Icc a b, IsTopSemiring add mul z u →
      ((z.1 = a ∧ u.1 = b) ∨ (z.1 = b ∧ u.1 = a)) ∧ IsCommutativeOp mul) ∧
    TopSemiringSpace a b = TopCommSemiringSpace a b ∧
    (∀ σ : ℝ, 0 < σ → ¬ ∃ add mul : C(ENNReal × ENNReal, ENNReal),
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        add (ENNReal.ofReal x, ENNReal.ofReal y) =
          ENNReal.ofReal ((x ^ (1 / σ) + y ^ (1 / σ)) ^ σ) ∧
        mul (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y))) ∧
    (¬ ∃ add mul : C(ENNReal × ENNReal, ENNReal),
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        add (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (max x y) ∧
        mul (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y))) :=
  ⟨fun _ _ _ _ h => vp hab h,
   Set.ext fun _ => ⟨fun ⟨z, u, h⟩ => ⟨z, u, h, (vp hab h).2⟩,
     fun ⟨z, u, h, _⟩ => ⟨z, u, h⟩⟩,
   fun _ _ ⟨_, mul, h⟩ => v4
     ⟨mul, fun x y hx hy => (h x y hx.le hy.le).2⟩,
   fun ⟨_, mul, h⟩ => v4
     ⟨mul, fun x y hx hy => (h x y hx.le hy.le).2⟩⟩

/-- Necessary and sufficient three-zone classification and uniqueness of all topological semirings
on `[0, 1]` with zero `0` and identity `1` (no multiplicative commutativity assumed), universal
duplication and quadruple laws `x + x = min e x` and `(x + x) + (x + x) = x + x`, additive
idempotence criterion `e = 1`, and uniqueness of `add = intervalMaxOp` for Archimedean
multiplications including `standardMulOp` and `lukasiewiczMulOp`. -/
theorem topological_semiring_three_zone_classification :
    (∀ add mul : IntervalOp 0 1,
      (add, mul) ∈ TopSemiringWithConsts 0 1 unitZero unitOne ↔
      ∃ D : ThreeZoneDatum, RealizesThreeZone D add mul) ∧
    (∀ (D₁ D₂ : ThreeZoneDatum) (add mul : IntervalOp 0 1),
      RealizesThreeZone D₁ add mul → RealizesThreeZone D₂ add mul →
      D₁.z = D₂.z ∧ D₁.e = D₂.e ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hx₂ : x.1 ≤ D₂.z.1) →
        (D₁.theta ⟨x.1, x.2.1, hx₁⟩).1 = (D₂.theta ⟨x.1, x.2.1, hx₂⟩).1) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hy₁ : y.1 ≤ D₁.z.1) →
        (hx₂ : x.1 ≤ D₂.z.1) → (hy₂ : y.1 ≤ D₂.z.1) →
        (D₁.lowerMul (⟨x.1, x.2.1, hx₁⟩, ⟨y.1, y.2.1, hy₁⟩)).1 =
          (D₂.lowerMul (⟨x.1, x.2.1, hx₂⟩, ⟨y.1, y.2.1, hy₂⟩)).1)) ∧
    (∀ (D : ThreeZoneDatum) (add mul : IntervalOp 0 1),
      RealizesThreeZone D add mul →
      IsAbsorbingElem add D.z ∧ add (unitOne, unitOne) = D.e ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (add (x, x)).1 = min D.e.1 x.1 ∧
        add (add (x, x), add (x, x)) = add (x, x)) ∧
      ((∀ x : Set.Icc (0 : ℝ) 1, add (x, x) = x) ↔ D.e = unitOne)) ∧
    (∀ add mul : IntervalOp 0 1,
      (add, mul) ∈ TopSemiringWithConsts 0 1 unitZero unitOne →
      (∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 → x.1 < 1 → mul (x, x) ≠ x) →
      add = intervalMaxOp) ∧
    (∀ add : IntervalOp 0 1,
      ((add, standardMulOp) ∈ TopSemiringWithConsts 0 1 unitZero unitOne ↔
        add = intervalMaxOp) ∧
      ((add, lukasiewiczMulOp) ∈ TopSemiringWithConsts 0 1 unitZero unitOne ↔
        add = intervalMaxOp)) := by
 let a (D:ThreeZoneDatum):jf:=
  ⟨D.z,D.e,D.hz_pos,D.hze,D.theta,D.htheta_anti,D.htheta_zero,D.htheta_z,
   D.lowerMul,D.hlower_mon,D.hlower_abs⟩
 let g (D:jf):ThreeZoneDatum:=
  ⟨D.z,D.e,D.hz_pos,D.hze,D.theta,D.htheta_anti,D.htheta_zero,D.htheta_z,
   D.tSub,D.htSub_mon,D.htSub_abs⟩
 have b : ∀(D:ThreeZoneDatum) (add mul:zY 0 1),
  RealizesThreeZone D add mul↔add=vn (a D)∧mul=vh (a D):=by
  intro D add mul;constructor
  · rintro⟨h1,h2,h3,h4,h5,h6⟩
    refine⟨?_,?_⟩
    · ext⟨x,y⟩;change (add (x,y)).1=q2 (a D) x y
      rcases qv x.1 D.z.1 with c|c<;>rcases qv y.1 D.z.1 with hy|hy
      · rw[h1 x y c hy,(qj (a D) x y).1 c hy]
      · rw[h2 x y c hy,(qj (a D) x y).2.1 c hy,qC D.z c]
      · rw[h3 x y c hy,(qj (a D) x y).2.2.1 c hy,qC D.z hy]
      · rw[h4 x y c hy,(qj (a D) x y).2.2.2 c hy]
    · ext⟨x,y⟩;dsimp[vh,a];split_ifs with h
      · rw[h5 x y h.1 h.2,qC D.z h.1,qC D.z h.2]
      · refine h6 x y ?_
        by_cases c:x.1≤D.z.1
        · exact z1 (q9 fun hy=>h ⟨c,hy.le⟩)
        · exact zA (v8 c)
  · rintro⟨rfl,rfl⟩
    refine⟨fun x y c hy=>(qj (a D) x y).1 c hy,fun x y c hy=>((qj (a D) x y).2.1 c hy).trans
     (by change min y.1 (D.theta (xc D.z x.1)).1=_;rw[qC D.z c]),
     fun x y c hy=>((qj (a D) x y).2.2.1 c hy).trans
      (by change min x.1 (D.theta (xc D.z y.1)).1=_;rw[qC D.z hy]),
     fun x y c hy=>(qj (a D) x y).2.2.2 c hy,
     fun x y c hy=>by
      dsimp[vh,a];rw[qO ⟨c,hy⟩,qC D.z c,qC D.z hy],
     fun x y r=>by
      dsimp[vh,a];split_ifs with h
      · rcases r with c|hy
        · have G:x.1=D.z.1:=qZ h.1 c
          rw[jt D.z c,(D.hlower_mon.2 _).1,qC D.z h.2];change y.1=min x.1 y.1;rw[G,qh h.2]
        · have v:y.1=D.z.1:=qZ h.2 hy
          rw[jt D.z hy,(D.hlower_mon.2 _).2,qC D.z h.1];change x.1=min x.1 y.1;rw[v,qo h.1]
      · rfl⟩
 have d : ∀t:zY 0 1,qK t i1→qA t i0 →
  xd qW t i0 i1:=fun t m k=>by
  have q:=vU m k;have p:=(zU m k).2.1
  have n : ∀x y w:qI,t (x,qW (y,w))=qW (t (x,y),t (x,w)):=fun x y w=>by
   rcases qv y.1 w.1 with h|h
   · rw[show qW (y,w)=w from qb (qf h)];exact qb (qf (p x y w h)).symm
   · rw[show qW (y,w)=y from qb (qm h)];exact qb (qm (p x w y h)).symm
  exact⟨⟨xx,vJ,m,n,
   fun x y w=>by rw[q _ w,n,q w x,q w y]⟩,k⟩
 refine⟨fun add mul=>⟨fun h=>by
  obtain⟨D,J,m⟩:=vm h;exact⟨g D,(b (g D) add mul).mpr ⟨J,m⟩⟩,
  fun⟨D,hD⟩=>by
   obtain⟨rfl,rfl⟩:=(b D add mul).mp hD
   exact(zO (a D)).1⟩,
  fun D₁ D₂ add mul h1 h2=>by
   obtain⟨B,F⟩:=(b D₁ add mul).mp h1;obtain⟨E,H⟩:=(b D₂ add mul).mp h2
   obtain⟨k,he,s,K⟩:=Qk (a D₁) (a D₂) (B.symm.trans E) (F.symm.trans H)
   refine⟨k,he,fun x f i=> ?_,fun x y f o i u=> ?_⟩
   · have:=s x f;rwa[qC D₁.z f,qC D₂.z i] at this
   · have:=K x y f o;rwa[qC D₁.z f,qC D₁.z o,qC D₂.z i,qC D₂.z u] at this,
  fun D add mul hD=>by
   obtain⟨rfl,rfl⟩:=(b D add mul).mp hD;obtain⟨_,_,k,he,_,_⟩:=zO (a D)
   exact⟨k,he,fun x=>⟨(jz (a D) x).1,(jz (a D) x).2.1⟩,(jz (a D) i0).2.2⟩,
  fun add mul h C=>v2 h C,
  fun add=>⟨⟨fun h=>v2 h fun x A f j=>by
   have:x.1*x.1=x.1:=qq qn j;nlinarith,
   fun h=>h.symm▸d ve jh vG⟩,
   ⟨fun h=>v2 h fun x A f j=>by
    have I:max 0 (x.1+x.1-1)=x.1:=qq qn j;rcases qv 0 (x.1+x.1-1) with l|l
    · rw[qf l] at I;linarith
    · rw[qm l] at I;linarith,
   fun h=>h.symm▸d vu jj vH⟩⟩⟩

/-- Partition of `TopSemiringWithConsts 0 1 unitZero unitOne` into the four pairwise disjoint
nonempty regimes I, II, III, IV, identification of `SemiringRegimeI ∪ SemiringRegimeII` with the
additively idempotent locus, and the exact invariant criterion for topological semiring
isomorphism. -/
theorem topological_semiring_four_regimes_and_isomorphism :
    TopSemiringWithConsts 0 1 unitZero unitOne =
      SemiringRegimeI ∪ SemiringRegimeII ∪ SemiringRegimeIII ∪ SemiringRegimeIV ∧
    SemiringRegimeI.Nonempty ∧ SemiringRegimeII.Nonempty ∧
    SemiringRegimeIII.Nonempty ∧ SemiringRegimeIV.Nonempty ∧
    Disjoint SemiringRegimeI SemiringRegimeII ∧
    Disjoint SemiringRegimeI SemiringRegimeIII ∧
    Disjoint SemiringRegimeI SemiringRegimeIV ∧
    Disjoint SemiringRegimeII SemiringRegimeIII ∧
    Disjoint SemiringRegimeII SemiringRegimeIV ∧
    Disjoint SemiringRegimeIII SemiringRegimeIV ∧
    SemiringRegimeI ∪ SemiringRegimeII =
      {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
        ∀ x : Set.Icc (0 : ℝ) 1, p.1 (x, x) = x} ∧
    (∀ (D₁ D₂ : ThreeZoneDatum) (add₁ mul₁ add₂ mul₂ : IntervalOp 0 1),
      RealizesThreeZone D₁ add₁ mul₁ → RealizesThreeZone D₂ add₂ mul₂ →
      ((∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
          conjugateOp φ add₁ = add₂ ∧ conjugateOp φ mul₁ = mul₂) ↔
       ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
         StrictMono (fun x : Set.Icc (0 : ℝ) 1 => (φ x : ℝ)) ∧
         φ unitZero = unitZero ∧ φ unitOne = unitOne ∧
         φ D₁.z = D₂.z ∧ φ D₁.e = D₂.e ∧
         (∀ x : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hx₂ : (φ x).1 ≤ D₂.z.1) →
           ∀ hth : (D₁.theta ⟨x.1, x.2.1, hx₁⟩).1 ∈ Set.Icc (0 : ℝ) 1,
             (φ ⟨(D₁.theta ⟨x.1, x.2.1, hx₁⟩).1, hth⟩).1 =
               (D₂.theta ⟨(φ x).1, (φ x).2.1, hx₂⟩).1) ∧
         (∀ x y : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hy₁ : y.1 ≤ D₁.z.1) →
           (hx₂ : (φ x).1 ≤ D₂.z.1) → (hy₂ : (φ y).1 ≤ D₂.z.1) →
           ∀ hxy : (D₁.lowerMul (⟨x.1, x.2.1, hx₁⟩, ⟨y.1, y.2.1, hy₁⟩)).1 ∈ Set.Icc (0 : ℝ) 1,
             (φ ⟨(D₁.lowerMul (⟨x.1, x.2.1, hx₁⟩, ⟨y.1, y.2.1, hy₁⟩)).1, hxy⟩).1 =
               (D₂.lowerMul (⟨(φ x).1, (φ x).2.1, hx₂⟩, ⟨(φ y).1, (φ y).2.1, hy₂⟩)).1))) := by
 have B:Qq 0 1 unitZero unitOne =
  SemiringRegimeI∪SemiringRegimeII∪SemiringRegimeIII∪SemiringRegimeIV:=by
  ext p;constructor
  · intro l
    obtain⟨D,E,_⟩:=vm l;obtain⟨_,_,j,he,_,_⟩:=zO D;have u:qA p.1 D.z:=E▸j
    have q:p.1 (unitOne,unitOne)=D.e:=E▸he;rcases q3 D.e.2.2 with b|v
    · have G:D.e=unitOne:=qb b
      rcases q3 D.z.2.2 with C|r
      · exact zA (zA (zA ⟨l,(qb C:D.z=unitOne)▸u,q.trans G⟩))
      · exact zA (zA (z1 ⟨l,⟨D.z,u,r⟩,q.trans G⟩))
    · rcases q3 D.hze with hze|r
      · have U:D.z=D.e:=qb hze;exact zA (z1 ⟨l,q.symm▸U▸u,q.symm▸v⟩)
      · exact z1 ⟨l,⟨D.z,u,q.symm▸r⟩,q.symm▸v⟩
  · rintro (((h|h)|h)|h)<;>exact h.1
 let mkP (z e:qa) (j:0<z) (hze:z≤e) (he:e≤1):=
  let D:=vS z e j hze he
  (vn D,vh D)
 have S:SemiringRegimeI.Nonempty:=by
  let D1:=vS 1 1 vt (qE 1) (qE 1);have k:=zO D1;exact⟨(vn D1,vh D1),k.1,k.2.2.1,k.2.2.2.1⟩
 have H:SemiringRegimeII.Nonempty:=by
  let D2:=vS (1/2) 1 (by norm_num) (by norm_num) (qE 1);have k:=zO D2
  exact⟨(vn D2,vh D2),k.1,⟨D2.z,k.2.2.1,by change (1/2:qa)<1;norm_num⟩,k.2.2.2.1⟩
 have N:SemiringRegimeIII.Nonempty:=by
  let D3:=vS (1/2) (1/2) (by norm_num) (qE _) (by norm_num);have k:=zO D3;have hze:D3.e=D3.z:=rfl
  exact⟨(vn D3,vh D3),k.1,k.2.2.2.1.symm▸hze.symm▸k.2.2.1,
   by rw[show (vn D3 (unitOne,unitOne)).1=(1/2:qa) from qq qn k.2.2.2.1];norm_num⟩
 have O:SemiringRegimeIV.Nonempty:=by
  let D4:=vS (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num);have k:=zO D4
  have L:(vn D4 (unitOne,unitOne)).1=2/3:=qq qn k.2.2.2.1
  exact⟨(vn D4,vh D4),k.1,⟨D4.z,k.2.2.1,by rw[L];change (1/3:qa)<2/3;norm_num⟩,
   by rw[L];norm_num⟩
 have K:jk SemiringRegimeI SemiringRegimeII:=vO.mpr
  fun _ ⟨_,C,_⟩ ⟨_,⟨z,j,c⟩,_⟩=>c.ne (qq qn (vx j C))
 have M:jk SemiringRegimeI SemiringRegimeIII:=vO.mpr
  fun _ ⟨_,_,b⟩ ⟨_,_,c⟩=>c.ne (qq qn b)
 have P:jk SemiringRegimeI SemiringRegimeIV:=vO.mpr
  fun _ ⟨_,_,b⟩ ⟨_,_,c⟩=>c.ne (qq qn b)
 have I:jk SemiringRegimeII SemiringRegimeIII:=vO.mpr
  fun _ ⟨_,_,b⟩ ⟨_,_,c⟩=>c.ne (qq qn b)
 have F:jk SemiringRegimeII SemiringRegimeIV:=vO.mpr
  fun _ ⟨_,_,b⟩ ⟨_,_,c⟩=>c.ne (qq qn b)
 have Q:jk SemiringRegimeIII SemiringRegimeIV:=vO.mpr
  fun _ ⟨_,hze,_⟩ ⟨_,⟨z,j,c⟩,_⟩=> c.ne (qq qn (vx j hze))
 have w:SemiringRegimeI∪SemiringRegimeII ={p∈Qq 0 1 unitZero unitOne |
  ∀x:qd (0:qa) 1,p.1 (x,x)=x}:=by
  ext p;constructor
  · rintro (⟨l,_,b⟩|⟨l,_,b⟩)<;>refine⟨l,?_⟩ <;>
     (obtain⟨D,E,_⟩:=vm l
      have T:D.e=i1:=(E▸(zO D).2.2.2.1).symm.trans b
      rw[E];exact(jz D i0).2.2.mpr T)
  · rintro⟨l,R⟩
    have b:p.1 (unitOne,unitOne)=unitOne:=R unitOne;obtain⟨z,j,_⟩:=xJ vt l.1.1 l.1.2.1
    rcases q3 z.2.2 with V|c
    · exact zA ⟨l,(qb V:z=unitOne)▸j,b⟩
    · exact z1 ⟨l,⟨z,j,c⟩,b⟩
 refine⟨B,S,H,N,O,K,M,P,I,F,Q,w,?_⟩
 intro D₁ D₂ add₁ mul₁ add₂ mul₂ V W
 let f:jf:=⟨D₁.z,D₁.e,D₁.hz_pos,D₁.hze,D₁.theta,D₁.htheta_anti,
  D₁.htheta_zero,D₁.htheta_z,D₁.lowerMul,D₁.hlower_mon,D₁.hlower_abs⟩
 let g:jf:=⟨D₂.z,D₂.e,D₂.hz_pos,D₂.hze,D₂.theta,D₂.htheta_anti,
  D₂.htheta_zero,D₂.htheta_z,D₂.lowerMul,D₂.hlower_mon,D₂.hlower_abs⟩
 have J : ∀(D:ThreeZoneDatum) (t:jf) (a m:zY 0 1),
  t=⟨D.z,D.e,D.hz_pos,D.hze,D.theta,D.htheta_anti,D.htheta_zero,D.htheta_z,
   D.lowerMul,D.hlower_mon,D.hlower_abs⟩ →
  RealizesThreeZone D a m → a=vn t∧m=vh t:=by
  rintro D _ a m rfl ⟨r1,r2,r3,r4,r5,r6⟩;refine⟨?_,?_⟩
  · ext⟨x,y⟩;change (a (x,y)).1=q2 _ x y
    rcases qv x.1 D.z.1 with o|o<;>rcases qv y.1 D.z.1 with hy|hy
    · rw[r1 x y o hy,(qj _ x y).1 o hy]
    · rw[r2 x y o hy,(qj _ x y).2.1 o hy,qC D.z o]
    · rw[r3 x y o hy,(qj _ x y).2.2.1 o hy,qC D.z hy]
    · rw[r4 x y o hy,(qj _ x y).2.2.2 o hy]
  · ext⟨x,y⟩;dsimp[vh];split_ifs with h
    · rw[r5 x y h.1 h.2,qC D.z h.1,qC D.z h.2]
    · refine r6 x y (by
       by_cases o:x.1≤D.z.1
       · exact z1 (q9 fun hy=>h ⟨o,hy.le⟩)
       · exact zA (v8 o))
 obtain⟨rfl,rfl⟩:=J D₁ f add₁ mul₁ rfl V;obtain⟨rfl,rfl⟩:=J D₂ g add₂ mul₂ rfl W
 refine(Qj f g).trans ⟨?_,?_⟩
 · rintro⟨φ,hm,h0,A,j,he,hth,ht⟩
   refine⟨φ,hm,h0,A,j,he,fun x d i _=> ?_,fun x y d n i s _=> ?_⟩
   · have:=hth x d;simp only[f,g,qC D₁.z d,qC D₂.z i] at this;exact this
   · have:=ht x y d n;simp only[f,g,qC D₁.z d,qC D₁.z n,qC D₂.z i,qC D₂.z s] at this;exact this
 · rintro⟨φ,hm,h0,A,j,he,hth,ht⟩
   refine⟨φ,hm,h0,A,j,he,fun x d=> ?_,fun x y d n=> ?_⟩
   · have i:(φ x).1≤D₂.z.1:=j▸hm.monotone (qP.mp d)
     simp only[f,g,qC D₁.z d,qC D₂.z i];exact hth x d i _
   · have i:(φ x).1≤D₂.z.1:=j▸hm.monotone (qP.mp d)
     have s:(φ y).1≤D₂.z.1:=j▸hm.monotone (qP.mp n)
     simp only[f,g,qC D₁.z d,qC D₁.z n,qC D₂.z i,qC D₂.z s];exact ht x y d n i s _

/-- Global topology and homotopy type of the unquotiented topological semiring moduli space
`TopSemiringSpace a b = TopCommSemiringSpace a b` (`a < b`): closedness (hence completeness),
decomposition into two disjoint nonempty clopen connected components exchanged by an isometric
reflection, 1-Lipschitz strong contractibility of both components and all canonical strata of
`TopSemiringWithConsts 0 1 unitZero unitOne`, homotopy equivalence to `Bool` (`S^0`), and a
weighted-sup-isometric Hilbert-cube embedding into `SemiringRegimeI`. -/
theorem topological_semiring_moduli_homotopy_type {a b : ℝ} (hab : a < b) :
    (∃ ea eb : Set.Icc a b, ea.1 = a ∧ eb.1 = b ∧
      IsClosed (TopSemiringSpace a b) ∧
      TopSemiringSpace a b =
        TopSemiringWithConsts a b ea eb ∪ TopSemiringWithConsts a b eb ea ∧
      Disjoint (TopSemiringWithConsts a b ea eb) (TopSemiringWithConsts a b eb ea) ∧
      HasNonexpansiveSDR (TopSemiringWithConsts a b ea eb) (intervalMaxOp, intervalMinOp) ∧
      HasNonexpansiveSDR (TopSemiringWithConsts a b eb ea) (intervalMinOp, intervalMaxOp) ∧
      IsConnected (TopSemiringWithConsts a b ea eb) ∧
      IsConnected (TopSemiringWithConsts a b eb ea) ∧
      (∃ R : IntervalOp a b × IntervalOp a b → IntervalOp a b × IntervalOp a b,
        Isometry R ∧ (∀ p, R (R p) = p) ∧
        R '' TopSemiringWithConsts a b ea eb = TopSemiringWithConsts a b eb ea) ∧
      IsHomotopyEquivBool (TopSemiringSpace a b)) ∧
    HasNonexpansiveSDR SemiringRegimeI (intervalMaxOp, intervalMinOp) ∧
    HasNonexpansiveSDR (SemiringRegimeI ∪ SemiringRegimeII) (intervalMaxOp, intervalMinOp) ∧
    HasNonexpansiveSDR (SemiringRegimeI ∪ SemiringRegimeIII) (intervalMaxOp, intervalMinOp) ∧
    HasNonexpansiveSDR
      {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne | p.2 = intervalMinOp}
      (intervalMaxOp, intervalMinOp) ∧
    (∃ Ψ : (ℕ → Set.Icc (0 : ℝ) 1) → IntervalOp 0 1 × IntervalOp 0 1,
      (∀ t : ℕ → Set.Icc (0 : ℝ) 1, Ψ t ∈ SemiringRegimeI) ∧
      Topology.IsEmbedding Ψ ∧
      ∀ t₁ t₂ : ℕ → Set.Icc (0 : ℝ) 1,
        dist (Ψ t₁) (Ψ t₂) = ⨆ k : ℕ, |(t₁ k).1 - (t₂ k).1| / (2 : ℝ) ^ (k + 2)) := by
 let ea:qd a b:=⟨a,qE a,hab.le⟩;let eb:qd a b:=⟨b,hab.le,qE b⟩;let φ:=zg hab;have a3:φ ea=i0:=xg hab
 have Z:φ eb=i1:=z9 hab;have ⟨B,C,D,a8⟩:=Z3 hab
 obtain⟨aa,ai,L,_,a1,l,al,a6,am,ae,M⟩:=k7;have a4:=xh.2.2.2.2.1
 have r:(Qx,Qy)∈Qq 0 1 unitZero unitOne:=⟨⟨xx,vJ,jg,
  fun x y w=>qb (min_max_distrib_left x.1 y.1 w.1),
  fun x y w=>qb (min_max_distrib_right x.1 y.1 w.1)⟩,xF⟩
 have W:(Qx,Qy)∈Qq a b ea eb:=by
  rw[←C,←D];have h0:φ.symm i0=ea:=φ.injective (by simp[a3])
  have O:φ.symm i1=eb:=φ.injective (by simp[Z]);rw[←h0,←O];exact jc φ.symm r
 let Hab (q:(zY a b×zY a b)×qI):zY a b×zY a b:=(qk φ.symm (qw (qk φ q.1.1) q.2),
  qk φ.symm (zq (qk φ q.1.2) q.2))
 have n : ∀p∈Qq a b ea eb,xd (qk φ p.1) (qk φ p.2) i0 i1:=fun p m=> a3▸Z▸jc φ m
 have g:Qu (Qq a b ea eb)
  (Qx,Qy):=by
  refine⟨W,Hab,?_,?_,?_,?_,?_,?_⟩
  · have ab:Continuous (fun q:zY 0 1×zY 0 1=> (qk φ.symm q.1,qk φ.symm q.2)):=
     ((xo φ.symm).comp qD).prodMk
     ((xo φ.symm).comp qz)
    have au:Continuous (fun q:(zY a b×zY a b)×qI=> ((qk φ q.1.1,qk φ q.1.2),q.2)):=
     (((xo φ).comp (qD.comp qD)).prodMk ((xo φ).comp (qz.comp qD))).prodMk qz
    exact ab.comp_continuousOn (M.comp au.continuousOn fun q hq=>⟨n q.1 hq.1,trivial⟩)
  · intro p m s
    have h0:φ.symm i0=ea:=φ.injective (by simp[a3]);have O:φ.symm i1=eb:=φ.injective (by simp[Z])
    rw[←h0,←O];exact jc φ.symm (l _ _ s (n p m))
  · intro p _
    have ax:qw (qk φ p.1) i0=qW:=qq Prod.fst (aa (qk φ p.1) (qk φ p.2))
    have aD:zq (qk φ p.2) i0=xi:=qq Prod.snd (aa (qk φ p.1) (qk φ p.2))
    exact vP (by change qk φ.symm (qw (qk φ p.1) i0)=_;rw[ax,C])
     (by change qk φ.symm (zq (qk φ p.2) i0)=_;rw[aD,D])
  · intro p m
    have av:qw (qk φ p.1) i1=qk φ p.1:=qq Prod.fst (ai _ _ (n p m))
    have ay:zq (qk φ p.2) i1=qk φ p.2:=qq Prod.snd (ai _ _ (n p m))
    exact vP (by change qk φ.symm (qw (qk φ p.1) i1)=_;rw[av,zn])
     (by change qk φ.symm (zq (qk φ p.2) i1)=_;rw[ay,zn])
  · intro s
    have aB:qk φ Qx=qW:=by rw[←C];exact zn φ.symm qW
    have aE:qk φ Qy=xi:=by rw[←D];exact zn φ.symm xi
    have aC:qw qW s=qW:=qq Prod.fst (L s);have az:zq xi s=xi:=qq Prod.snd (L s)
    exact vP (by dsimp only[Hab];rw[aB,aC,C])
     (by dsimp only[Hab];rw[aE,az,D])
  · intro j v i o s
    have hd:0<b-a:=zH.mpr hab;have O:=n j v;have h2:=n i o;refine q4 ?_ ?_
    · dsimp[Hab];rw[B]
      have af:(b-a)*dist (qk φ j.1) (qk φ i.1)=dist j.1 i.1:=by
       rw[←B,zn,zn]
      exact((zZ ((a4 _ _ O.1.1 h2.1.1 s).trans (zE xB s.2.2)) hd.le).trans af.le).trans (qp _ _)
    · dsimp[Hab];rw[B]
      have af:(b-a)*dist (qk φ j.2) (qk φ i.2)=dist j.2 i.2:=by
       rw[←B,zn,zn]
      exact((zZ ((a1 _ _ O.2 h2.2 s).trans (zE xB s.2.2)) hd.le).trans af.le).trans (zT _ _)
 let F:=xN a b;let R (p:zY a b×zY a b):zY a b×zY a b:=(qk F p.1,qk F p.2)
 have f:Isometry R:=Isometry.of_dist_eq fun j i=>by
  simp only[R,Prod.dist_eq];rw[vq,vq]
 have c : ∀p,R (R p)=p:=fun p=>vP (zn F p.1) (zn F p.2)
 have N:F ea=eb:=qb (by dsimp[F,xN,ea,eb];ring)
 have P:F eb=ea:=qb (by dsimp[F,xN,ea,eb];ring)
 have U:R '' Qq a b ea eb=Qq a b eb ea:=by
  ext p;constructor
  · rintro⟨q,hq,rfl⟩;have h':=jc F hq;rwa[N,P] at h'
  · intro m
    refine⟨R p,?_,c p⟩
    have h':=jc F m;rwa[P,N] at h'
 have a0:R (Qx,Qy)=(Qy,Qx):=vP a8 (by rw[←a8];exact zn F Qx)
 have E:Qu (Qq a b eb ea)
  (Qy,Qx):=by
  obtain⟨aj,H,Hc,Hp,H0,H1,Hf,Hl⟩:=g;rw[←U,←a0]
  refine⟨⟨_,aj,rfl⟩,fun q=>R (H (R q.1,q.2)),f.continuous.comp_continuousOn
   (Hc.comp ((f.continuous.comp qD).prodMk qz).continuousOn
    fun q ⟨⟨p,m,K⟩,_⟩=>⟨by dsimp;rw[←K,c];exact m,trivial⟩),
   fun _ ⟨p,m,K⟩ s=>⟨H (p,s),Hp p m s,by dsimp only;rw[←K,c]⟩,
   fun _ ⟨p,m,K⟩=>by dsimp only;rw[←K,c,H0 p m],
   fun _ ⟨p,m,K⟩=>by dsimp only;rw[←K,c,H1 p m],
   fun s=>by dsimp only;rw[c,Hf s],
   fun _ ⟨j,v,O⟩ _ ⟨i,o,h2⟩ s=>by
    dsimp only;rw[←O,←h2,f.dist_eq,c,c,f.dist_eq]
    exact Hl j v i o s⟩
 have J:TopSemiringSpace a b =
  Qq a b ea eb∪Qq a b eb ea:=by
  ext p;constructor
  · rintro⟨z,u,h⟩
    rcases (vp hab h).1 with ⟨hz,hu⟩|⟨hz,hu⟩
    · exact zA ((qb hz:z=ea)▸(qb hu:u=eb)▸h)
    · exact z1 ((qb hz:z=eb)▸(qb hu:u=ea)▸h)
  · rintro (h|h)<;>[exact⟨ea,eb,h⟩;exact⟨eb,ea,h⟩]
 have Y:jk (Qq a b ea eb) (Qq a b eb ea):=vO.mpr fun _ O h2=> hab.ne (qq qn (zQ O.1.1 h2.1.1))
 have T:=jQ ea eb;have Q:=jQ eb ea;have an:Qz (TopSemiringSpace a b):=Z2 J T Q Y g E
 let H01 (q:(zY 0 1×zY 0 1)×qI):zY 0 1×zY 0 1:=(qw q.1.1 q.2,zq q.1.2 q.2)
 have d : ∀S:Set (zY 0 1×zY 0 1),S⊆Qq 0 1 unitZero unitOne →(Qx,Qy)∈S →(∀p∈S,∀s:qI,H01 (p,s)∈S) →
  Qu S (Qx,Qy):=fun S I ad aF=>
  ⟨ad,H01,M.mono (Set.prod_mono I Set.Subset.rfl),aF,
   fun p _=>aa p.1 p.2,fun p m=>ai p.1 p.2 (I m),L,
   fun j v i o s=>q4 (((a4 _ _ (I v).1.1 (I o).1.1 s).trans (zE xB s.2.2)).trans (qp _ _))
    (((a1 _ _ (I v).2 (I o).2 s).trans (zE xB s.2.2)).trans (zT _ _))⟩
 have A:(Qx,Qy)∈SemiringRegimeI:=⟨r,xa,(xa i1).1⟩
 let Ψ (t : ℕ → qI):zY 0 1×zY 0 1:=(Qx,qk qL (zS t));have a5 : ∀t,Ψ t∈SemiringRegimeI:=fun t=>by
  obtain⟨hm,_,hz⟩:=vM.1 t;have ac:qK (qk qL (zS t)) i1:=xR▸qG qL hm
  have ah:qA (qk qL (zS t)) i0:=xS▸zj qL hz;have a9:=vU ac ah;have aq:=(zU ac ah).2.1
  have ak : ∀x y w:qI,(Ψ t).2 (x,qW (y,w)) =
   qW ((Ψ t).2 (x,y),(Ψ t).2 (x,w)):=fun x y w=>by
   rcases qv y.1 w.1 with h|h
   · rw[show qW (y,w)=w from qb (qf h)];exact qb (qf (aq x y w h)).symm
   · rw[show qW (y,w)=y from qb (qm h)];exact qb (qm (aq x w y h)).symm
  exact⟨⟨⟨xx,vJ,ac,ak,
   fun x y w=>(a9 (qW (x,y)) w).trans ((ak w x y).trans (by rw[a9 w x,a9 w y];rfl))⟩,ah⟩,
   xa,(xa i1).1⟩
 have V : ∀t₁ t₂,dist (Ψ t₁) (Ψ t₂) =
  ⨆ k : ℕ,|(t₁ k).1-(t₂ k).1| / (2:qa)^(k+2):=fun t₁ t₂=>by
  simp only[Ψ,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact(vq 0 1 _ _).trans (vM.2.1 t₁ t₂)
 have X:Continuous Ψ:=qe.prodMk ((xo qL).comp vM.2.2.continuous)
 have a2:Function.Injective Ψ:=fun t₁ t₂ h=> vM.2.2.injective (by
  have:=qq (qk qL) (qq Prod.snd h);have aA:=zn qL (zS t₁);have aw:=zn qL (zS t₂)
  exact aA.symm.trans (this.trans aw))
 exact⟨⟨ea,eb,rfl,rfl,J▸T.union Q,J,Y,g,E,Z1 g,Z1 E,⟨R,f,c,U⟩,an⟩,
  d SemiringRegimeI (fun _ h=>h.1) A
   (fun p ⟨m,hz,he⟩ s=>⟨l p.1 p.2 s m,al p.1 p.2 s m hz,a6 p.1 p.2 s m he⟩),
  d (SemiringRegimeI∪SemiringRegimeII)
   (by rintro _ (h|h)<;>exact h.1) (zA A)
   (fun p m s=>by
    have ⟨hsr,he⟩:xd p.1 p.2 i0 i1∧p.1 (i1,i1)=i1:=
     m.elim (fun h=>⟨h.1,h.2.2⟩) (fun h=>⟨h.1,h.2.2⟩)
    have G:=l p.1 p.2 s hsr;have ap:=a6 p.1 p.2 s hsr he;obtain⟨z',ao,_⟩:=xJ vt G.1.1 G.1.2.1
    rcases q3 z'.2.2 with O|ag
    · exact zA ⟨G,(qb O:z'=unitOne)▸ao,ap⟩
    · exact z1 ⟨G,⟨z',ao,ag⟩,ap⟩),
  d (SemiringRegimeI∪SemiringRegimeIII)
   (by rintro _ (h|h)<;>exact h.1) (zA A)
   (fun p m s=>by
    have ⟨hsr,hze⟩:xd p.1 p.2 i0 i1∧qA p.1 (p.1 (i1,i1)):=
     m.elim (fun h=>⟨h.1,h.2.2.symm▸h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
    have G:=l p.1 p.2 s hsr;have a7:=am p.1 p.2 s hsr hze
    rcases q3 ((H01 (p,s)).1 (unitOne,unitOne)).2.2 with O|ag
    · have ar:(H01 (p,s)).1 (unitOne,unitOne)=unitOne:=qb O;exact zA ⟨G,ar▸a7,ar⟩
    · exact z1 ⟨G,a7,ag⟩),
  d {p∈Qq 0 1 unitZero unitOne|p.2=Qy} (fun _ h=>h.1) ⟨r,rfl⟩
   (fun p ⟨m,hm⟩ s=>⟨l p.1 p.2 s m,by dsimp[H01];rw[hm];exact ae s⟩),
  ⟨Ψ,a5,(X.isClosedEmbedding a2).isEmbedding,V⟩⟩

/-- Exact closed-form supremum-norm distance `(2^(σ / 2) - 1) / (2^(σ / 2) + 1)` and uniform
tropical convergence of the `σ`-power deformed additions (`σ → 0⁺`), continuity of the absorbing
element on `TopCommMonoidWithUnit 0 1 unitZero`, and complete isomorphism-orbit closure and
closed-orbit classification on `ISemigroupSpace` and `InvolutionCommMonoidSpace` (including exact
constant distance `1` between the two loci). -/
theorem campion_power_addition_exact_distance_and_orbit_closures :
    (∃ P : ℝ → IntervalOp 0 1,
      (∀ σ : ℝ, 0 < σ →
        IsCampionPowerAdd σ (P σ) ∧
        (∀ m : IntervalOp 0 1, IsCampionPowerAdd σ m → m = P σ) ∧
        P σ ∈ monoidIsoOrbit standardAddOp ∧
        dist (P σ) intervalMaxOp = ((2 : ℝ) ^ (σ / 2) - 1) / ((2 : ℝ) ^ (σ / 2) + 1)) ∧
      Filter.Tendsto P (nhdsWithin 0 (Set.Ioi 0)) (nhds intervalMaxOp)) ∧
    (∃ zMap : IntervalOp 0 1 → Set.Icc (0 : ℝ) 1,
      (∀ m ∈ TopCommMonoidWithUnit 0 1 unitZero, IsAbsorbingElem m (zMap m)) ∧
      ContinuousOn zMap (TopCommMonoidWithUnit 0 1 unitZero)) ∧
    closure (monoidIsoOrbit standardAddOp) = ISemigroupSpace ∧
    closure (monoidIsoOrbit nilpotentAddOp) = ISemigroupSpace ∧
    (∀ m ∈ ISemigroupSpace, IsClosed (monoidIsoOrbit m) ↔ m = intervalMaxOp) ∧
    IsClosed InvolutionCommMonoidSpace ∧
    (∃ sStd sLuk sMin : IntervalOp 0 1,
      sStd ∈ InvolutionCommMonoidSpace ∧
      sLuk ∈ InvolutionCommMonoidSpace ∧
      sMin ∈ InvolutionCommMonoidSpace ∧
      (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ sStd = sLuk) ∧
      (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ sStd = sMin) ∧
      (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ sLuk = sMin) ∧
      closure (monoidIsoOrbit sStd) = InvolutionCommMonoidSpace ∧
      closure (monoidIsoOrbit sLuk) = InvolutionCommMonoidSpace ∧
      (∀ m ∈ InvolutionCommMonoidSpace,
        (closure (monoidIsoOrbit m) ∩ monoidIsoOrbit sMin).Nonempty) ∧
      (∀ m ∈ InvolutionCommMonoidSpace,
        IsClosed (monoidIsoOrbit m) ↔ m ∈ monoidIsoOrbit sMin)) ∧
    (∀ m₁ ∈ InvolutionCommMonoidSpace, ∀ m₂ ∈ ISemigroupSpace, dist m₁ m₂ = 1) := by
 have d:standardAddOp=za:=by ext p;dsimp[standardAddOp,za];ring
 have g : ∀σ:qa,0 < σ→IsCampionPowerAdd σ (zy σ):=fun σ hσ=>
  ⟨fun u v t=>qb (by dsimp only[zy];rw[jA hσ];change (if _ then i1 else _).1=1;rw[qO t];rfl),
   fun u v w r=>by
    have x : ¬(u.1=1∨v.1=1):=by rintro (h|h)<;>linarith
    dsimp only[zy];rw[jA hσ];change (if _ then i1 else _).1=_;rw[zL x]⟩
 obtain⟨a,t,A,y,i,k,n,s,q,j,f,c⟩:=kJ
 refine⟨⟨zy,fun σ hσ=> ?_,ko.2⟩,⟨zs,fun m ⟨hm,hc⟩=>(zN hm hc).1,jm⟩,d.symm▸xH.1,xH.2,
  fun m ⟨hm,hz⟩=>kS hm hz,
  a,
  ⟨jH,jF,xC,t,A,y,i,k,n,s,q,j,f⟩,
  c⟩
 obtain⟨⟨φ,hφ⟩,hm,_,_,hd⟩:=ko.1 σ hσ;have o:φ i0=i0:=zQ (hφ▸qG φ xn) hm
 refine⟨g σ hσ,fun m l=> ?_,d.symm▸⟨φ,o,hφ⟩,hd⟩
 ext⟨u,v⟩
 by_cases b:u.1=1∨v.1=1
 · rw[l.1 u v b,(g σ hσ).1 u v b]
 · have w:u.1<1:=qy u.2.2 fun h=>b (zA h)
   have r:v.1<1:=qy v.2.2 fun h=>b (z1 h);rw[l.2 u v w r,(g σ hσ).2 u v w r]

/-- Exact four-regime closure diamond and unique closed semiring-isomorphism orbit in
`TopSemiringWithConsts 0 1 unitZero unitOne`: continuity of `(z, e)`, closedness and dense strict
and nilpotent orbits in `SemiringRegimeI`, intermediate closures `I ∪ II` and `I ∪ III`, relative
openness and density of `SemiringRegimeIV`, and `{(intervalMaxOp, intervalMinOp)}` as the sole
closed isomorphism class across all four regimes. -/
theorem semiring_four_regime_diamond_stratification :
    (∃ invMap : IntervalOp 0 1 × IntervalOp 0 1 → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      ContinuousOn invMap (TopSemiringWithConsts 0 1 unitZero unitOne) ∧
      ∀ p ∈ TopSemiringWithConsts 0 1 unitZero unitOne,
        IsAbsorbingElem p.1 (invMap p).1 ∧ (invMap p).2 = p.1 (unitOne, unitOne)) ∧
    closure SemiringRegimeI = SemiringRegimeI ∧
    closure (semiringIsoOrbit (intervalMaxOp, standardMulOp)) = SemiringRegimeI ∧
    closure (semiringIsoOrbit (intervalMaxOp, lukasiewiczMulOp)) = SemiringRegimeI ∧
    closure SemiringRegimeII = SemiringRegimeI ∪ SemiringRegimeII ∧
    closure SemiringRegimeIII = SemiringRegimeI ∪ SemiringRegimeIII ∧
    closure SemiringRegimeIV = TopSemiringWithConsts 0 1 unitZero unitOne ∧
    (∃ U : Set (IntervalOp 0 1 × IntervalOp 0 1), IsOpen U ∧
      SemiringRegimeIV = TopSemiringWithConsts 0 1 unitZero unitOne ∩ U) ∧
    (∀ p ∈ TopSemiringWithConsts 0 1 unitZero unitOne,
      (intervalMaxOp, intervalMinOp) ∈ closure (semiringIsoOrbit p)) ∧
    (∀ p ∈ TopSemiringWithConsts 0 1 unitZero unitOne,
      IsClosed (semiringIsoOrbit p) ↔ p = (intervalMaxOp, intervalMinOp)) := by
 obtain⟨c,k,q,o,h,n,i,f,b,d⟩:=kf
 have l:SemiringRegimeI ={p∈Qq 0 1 unitZero unitOne | zs p.1=i1∧p.1 (i1,i1)=i1}:=by
  ext p;refine and_congr_right fun hp=>and_congr_left fun _=>
   ⟨fun hz=>((zN hp.1.1 hp.1.2.1).2 i1 hz).symm,
    fun hz=>by have r:=(zN hp.1.1 hp.1.2.1).1;rwa[hz] at r⟩
 have j:SemiringRegimeII ={p∈Qq 0 1 unitZero unitOne | (zs p.1).1<1∧p.1 (i1,i1)=i1}:=by
  ext p;refine and_congr_right fun hp=>and_congr_left fun _=>
   ⟨fun⟨z,hz,a⟩=>((zN hp.1.1 hp.1.2.1).2 z hz)▸a,fun a=>⟨zs p.1,(zN hp.1.1 hp.1.2.1).1,a⟩⟩
 have g:SemiringRegimeIII ={p∈Qq 0 1 unitZero unitOne | zs p.1=p.1 (i1,i1)∧(p.1 (i1,i1)).1<1}:=by
  ext p;refine and_congr_right fun hp=>and_congr_left fun _=>
   ⟨fun hze=>((zN hp.1.1 hp.1.2.1).2 _ hze).symm,fun hze=>hze▸(zN hp.1.1 hp.1.2.1).1⟩
 have m:SemiringRegimeIV ={p∈Qq 0 1 unitZero unitOne |
  (zs p.1).1<(p.1 (i1,i1)).1∧(p.1 (i1,i1)).1<1}:=by
  ext p;refine and_congr_right fun hp=>and_congr_left fun _=>
   ⟨fun⟨z,hz,a⟩=>((zN hp.1.1 hp.1.2.1).2 z hz)▸a,fun a=>⟨zs p.1,(zN hp.1.1 hp.1.2.1).1,a⟩⟩
 rw[l,j,g,m]
 exact⟨⟨fun p=>(zs p.1,p.1 (unitOne,unitOne)),c,fun p hp=>⟨(zN hp.1.1 hp.1.2.1).1,rfl⟩⟩,
  k,q,o,h,n,i,f,b,d⟩

/-- Non-absorbing-zero topological bi-monoid semirings on `[a, b]` (`a < b`): closedness,
partition into four pairwise disjoint nonempty clopen sectors `(0_R, 1_R) ∈ {(a, a), (a, b),
(b, a), (b, b)}` (containing tropical max-plus `(intervalMaxOp, standardAddOp)` in the `(0, 0)`
sector), forced additive idempotence and 1-Lipschitz strong contractibility of the coincident-unit
sectors `(a, a)` and `(b, b)`, and failure of automatic multiplicative commutativity in every one
of the four sectors. -/
theorem nonabsorbing_bimonoid_semiring_four_sectors {a b : ℝ} (hab : a < b) :
    (intervalMaxOp, standardAddOp) ∈ TopBiMonoidSemiringWithConsts 0 1 unitZero unitZero ∧
    ∃ ea eb : Set.Icc a b, ea.1 = a ∧ eb.1 = b ∧
      IsClosed (TopBiMonoidSemiringSpace a b) ∧
      TopBiMonoidSemiringSpace a b =
        TopBiMonoidSemiringWithConsts a b ea ea ∪ TopBiMonoidSemiringWithConsts a b ea eb ∪
        TopBiMonoidSemiringWithConsts a b eb ea ∪ TopBiMonoidSemiringWithConsts a b eb eb ∧
      (∀ z₁ u₁ z₂ u₂ : Set.Icc a b, (z₁, u₁) ≠ (z₂, u₂) →
        Disjoint (TopBiMonoidSemiringWithConsts a b z₁ u₁)
          (TopBiMonoidSemiringWithConsts a b z₂ u₂)) ∧
      (∀ z u : Set.Icc a b, (z = ea ∨ z = eb) → (u = ea ∨ u = eb) →
        IsClosed (TopBiMonoidSemiringWithConsts a b z u) ∧
        (∃ p ∈ TopBiMonoidSemiringWithConsts a b z u, ¬ IsCommutativeOp p.2)) ∧
      (∀ p ∈ TopBiMonoidSemiringWithConsts a b ea ea, ∀ x : Set.Icc a b, p.1 (x, x) = x) ∧
      (∀ p ∈ TopBiMonoidSemiringWithConsts a b eb eb, ∀ x : Set.Icc a b, p.1 (x, x) = x) ∧
      HasNonexpansiveSDR (TopBiMonoidSemiringWithConsts a b ea ea)
        (intervalMaxOp, intervalMaxOp) ∧
      HasNonexpansiveSDR (TopBiMonoidSemiringWithConsts a b eb eb)
        (intervalMinOp, intervalMinOp) := by
 have a7:standardAddOp=za:=by ext p;dsimp[standardAddOp,za];ring
 let ea:qd a b:=⟨a,qE a,hab.le⟩;let eb:qd a b:=⟨b,hab.le,qE b⟩;let φ:=zg hab;have d:φ ea=i0:=xg hab
 have T:φ eb=i1:=z9 hab;have M:φ.symm i0=ea:=φ.injective (by simp[d])
 have a2:φ.symm i1=eb:=φ.injective (by simp[T])
 have B:TopBiMonoidSemiringSpace a b =Qr a b ea ea∪Qr a b ea eb ∪
  Qr a b eb ea∪Qr a b eb eb:=by
  ext p;constructor
  · rintro⟨z,u,h⟩
    rcases z2 h.1 with X|X <;>
     rcases z2 h.2.2.1 with hu|hu
    · have Z:z=ea:=qb X;have U:u=ea:=qb hu;subst Z U;exact zA (zA (zA h))
    · have Z:z=ea:=qb X;have W:u=eb:=qb hu;subst Z W;exact zA (zA (z1 h))
    · have a4:z=eb:=qb X;have U:u=ea:=qb hu;subst a4 U;exact zA (z1 h)
    · have a4:z=eb:=qb X;have W:u=eb:=qb hu;subst a4 W;exact z1 h
  · rintro (((h|h)|h)|h)
    · exact⟨ea,ea,h⟩
    · exact⟨ea,eb,h⟩
    · exact⟨eb,ea,h⟩
    · exact⟨eb,eb,h⟩
 have Y : ∀z₁ u₁ z₂ u₂:qd a b,(z₁,u₁)≠(z₂,u₂) →jk (Qr a b z₁ u₁)
  (Qr a b z₂ u₂):=fun z₁ u₁ z₂ u₂ aa=>
  vO.mpr fun _ h1 h2=>aa (vP (zQ h1.1 h2.1) (zQ h1.2.2.1 h2.2.2.1))
 have j : ∀{a0 O:zY 0 1} {z u:qI} (D:qI≃ₜqd a b),x7 a0 O z u → ¬zD O →
  ∃p∈Qr a b (D z) (D u),¬zD p.2:=
  fun {a0 O _ _} D h a9=>⟨(qk D a0,qk D O),xZ D h,fun hc=>a9 (by simpa[zn] using xj D.symm hc)⟩
 have C : ∀z u:qd a b,(z=ea∨z=eb)→(u=ea∨u=eb) →zI (Qr a b z u) ∧
  ∃p∈Qr a b z u,¬zD p.2:=by
  intro z u X hu;refine⟨vk z u,?_⟩
  rcases X with rfl|rfl<;>rcases hu with rfl|rfl
  · rw[←M];exact j φ.symm kM.1 kM.2
  · rw[←M,←a2];exact j φ.symm kL.1 kL.2
  · have a1:(qL.trans φ.symm) i0=eb:=by simp[xR,a2]
    have ab:(qL.trans φ.symm) i1=ea:=by simp[xS,M]
    rw[←a1,←ab];exact j (qL.trans φ.symm) kL.1 kL.2
  · have a1:(qL.trans φ.symm) i0=eb:=by simp[xR,a2]
    rw[←a1];exact j (qL.trans φ.symm) kM.1 kM.2
 have G : ∀p∈Qr a b ea ea,
  ∀x:qd a b,p.1 (x,x)=x:=fun p r x=>by
  have h0:=jx (d▸xZ φ r) (φ x);exact φ.injective (by simpa[qk] using h0)
 have E : ∀p∈Qr a b eb eb,
  ∀x:qd a b,p.1 (x,x)=x:=fun p r x=>by
  let D:=φ.trans qL
  have a5:D eb=i0:=by simp[D,T,xS]
  have h0:=jx (a5▸xZ D r) (D x);exact D.injective (by simpa[qk] using h0)
 have ⟨g,f,_,_⟩:=Z3 hab;obtain⟨a8,a6,K,_,L,_,_,_,_,A⟩:=xh
 have F:(Qx,Qx)∈Qr a b ea ea:=⟨⟨fun x y z=>qb (xs x.1 y.1 z.1),
  fun x=>⟨qb (qf x.2.1),qb (qm x.2.1)⟩⟩,
  fun x y=>qb (kc x.1 y.1),
  ⟨fun x y z=>qb (xs x.1 y.1 z.1),fun x=>⟨qb (qf x.2.1),qb (qm x.2.1)⟩⟩,
  fun x y w=>qb (sup_sup_distrib_left x.1 y.1 w.1),
  fun x y w=>qb (sup_sup_distrib_right x.1 y.1 w.1)⟩
 let Haa (q:(zY a b×zY a b)×qI):zY a b×zY a b:=(qk φ.symm (qw (qk φ q.1.1) q.2),
  qk φ.symm (qw (qk φ q.1.2) q.2))
 have t:Qu (Qr a b ea ea) (Qx,Qx):=⟨F,Haa,((xo φ.symm).comp_continuousOn
  (A.comp (((xo φ).comp (qD.comp qD)).prodMk qz).continuousOn fun q hq=>
   ⟨d▸qG φ hq.1.1,trivial⟩)).prodMk
  ((xo φ.symm).comp_continuousOn (A.comp (((xo φ).comp (qz.comp qD)).prodMk
   qz).continuousOn fun q hq=> ⟨d▸qG φ hq.1.2.2.1,trivial⟩)),
  fun p r s=>M▸xZ φ.symm (Qe _ _ s (d▸xZ φ r)),
  fun _ _=>vP (by change qk φ.symm (qw _ i0)=_;rw[a8,f])
   (by change qk φ.symm (qw _ i0)=_;rw[a8,f]),
  fun p r=>vP
   (by change qk φ.symm (qw _ i1)=_;rw[a6 _ (d▸qG φ r.1),zn])
   (by change qk φ.symm (qw _ i1)=_;rw[a6 _ (d▸qG φ r.2.2.1),zn]),
  fun s=>by
   have J:qk φ Qx=qW:=by rw[←f];exact zn φ.symm qW
   exact vP (by dsimp only[Haa];rw[J,K,f])
    (by dsimp only[Haa];rw[J,K,f]),
  fun l o k n s=>by
   have hd:0<b-a:=zH.mpr hab;refine q4 ?_ ?_
   · dsimp[Haa];rw[g]
     have V:(b-a)*dist (qk φ l.1) (qk φ k.1)=dist l.1 k.1:=by
      rw[←g,zn,zn]
     exact((zZ ((L _ _ (d▸qG φ o.1) (d▸qG φ n.1) s).trans
      (zE xB s.2.2)) hd.le).trans V.le).trans (qp _ _)
   · dsimp[Haa];rw[g]
     have V:(b-a)*dist (qk φ l.2) (qk φ k.2)=dist l.2 k.2:=by
      rw[←g,zn,zn]
     exact((zZ ((L _ _ (d▸qG φ o.2.2.1) (d▸qG φ n.2.2.1) s).trans
      (zE xB s.2.2)) hd.le).trans V.le).trans (zT _ _)⟩
 let m:=xN a b;let R (p:zY a b×zY a b):zY a b×zY a b:=(qk m p.1,qk m p.2)
 have i:Isometry R:=Isometry.of_dist_eq fun l k=>by
  simp only[R,Prod.dist_eq];rw[vq,vq]
 have c : ∀p,R (R p)=p:=fun p=>vP (zn m p.1) (zn m p.2)
 have N:m ea=eb:=qb (by dsimp[m,xN,ea,eb];ring)
 have P:m eb=ea:=qb (by dsimp[m,xN,ea,eb];ring)
 have S:R '' Qr a b ea ea =
  Qr a b eb eb:=by
  ext p;constructor
  · rintro⟨q,hq,rfl⟩;exact N▸xZ m hq
  · intro r;exact⟨R p,P▸xZ m r,c p⟩
 have Q:R (Qx,Qx)=(Qy,Qy):=by
  have J:qk m (Qx:zY a b)=Qy:=by
   ext p;change a+b-max (a+b-p.1.1) (a+b-p.2.1)=min p.1.1 p.2.1;rcases qv p.1.1 p.2.1 with h|h
   · rw[qm (by linarith),qo h];ring
   · rw[qf (by linarith),qh h];ring
  exact vP J J
 have I:Qu (Qr a b eb eb)
  (Qy,Qy):=by
  obtain⟨a3,H,Hc,Hp,H0,H1,Hf,Hl⟩:=t;rw[←S,←Q]
  refine⟨⟨_,a3,rfl⟩,fun q=>R (H (R q.1,q.2)),i.continuous.comp_continuousOn
   (Hc.comp ((i.continuous.comp qD).prodMk qz).continuousOn
    fun q ⟨⟨p,r,v⟩,_⟩=>⟨by dsimp;rw[←v,c];exact r,trivial⟩),
   fun _ ⟨p,r,v⟩ s=>⟨H (p,s),Hp p r s,by dsimp only;rw[←v,c]⟩,
   fun _ ⟨p,r,v⟩=>by dsimp only;rw[←v,c,H0 p r],
   fun _ ⟨p,r,v⟩=>by dsimp only;rw[←v,c,H1 p r],
   fun s=>by dsimp only;rw[c,Hf s],
   fun _ ⟨l,o,h1⟩ _ ⟨k,n,h2⟩ s=>by
    dsimp only;rw[←h1,←h2,i.dist_eq,c,c,i.dist_eq]
    exact Hl l o k n s⟩
 exact⟨a7.symm▸kR,ea,eb,rfl,rfl,B▸(((vk ea ea).union (vk ea eb)).union
  (vk eb ea)).union (vk eb eb),
  B,Y,C,G,E,t,I⟩

end Mathoverflow426602

end
