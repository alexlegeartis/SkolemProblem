import SkolemHeightMachine

/-! # Numerical section identities for the height system

The six families of identities all equate products of portal polynomials
or products of sections read in chart coordinates. Multipliers are the
only free witnesses to these identities: the list of factors is produced
from the section and transfer tables.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Factor := Bool × List Poly × Poly × ℕ
abbrev Claim := List Factor × List Factor

def localFactor (x : List Poly) (p : Poly) : Factor := (true,x,p,1)
def ambient (p : Poly) (k := 1) : Factor := (false,[],p,k)
def factor (z : List ℕ) (a : Factor) :=
  pow (cond a.1 (pull (a.2.1.map (code z)) a.2.2.1) (code z a.2.2.1)) a.2.2.2
def mon (z : List ℕ) (a : List Factor) := product (a.map (factor z))
def difference (p : Claim) (z : List ℕ) := sub (mon z p.1) (mon z p.2)

section Models
variable {K : Type} [Field K] [CharZero K] {α : K} {m n : ℕ} {x : Fin n → K}
    {z : List ℕ} {u : Point} {p q : GridPoly K n} {a b : Factor} {l r : List Factor}

theorem Sim.pow_one (h : Sim α x u p) : Sim α x (HeightMachine.pow u 1) p := by
  simpa only [Sim,GridPoly.pow,one_mul,_root_.pow_one] using h.pow 1

theorem sim_local (hz : z.map Nat.cast = List.ofFn x) (f : Fin m → Poly) (p : Poly) :
    Sim α x (factor z (localFactor (List.ofFn f) p))
      ((GridPoly.ofCode α m p).bind fun i => GridPoly.ofCode α n (f i)) := by
  simp only [factor,localFactor,cond_true,List.map_ofFn,Function.comp_def]
  exact (sim_pull (fun i => sim_code hz (f i)) p).pow_one

theorem sim_ambient (hz : z.map Nat.cast = List.ofFn x) (p : Poly) :
    Sim α x (factor z (ambient p)) (GridPoly.ofCode α n p) :=
  (sim_code hz p).pow_one

theorem sim_power (hz : z.map Nat.cast = List.ofFn x) (p : Poly) (k : ℕ) :
    Sim α x (factor z (ambient p k)) ((GridPoly.ofCode α n p).pow k) :=
  (sim_code hz p).pow k

theorem sim_single (h : Sim α x (factor z a) p) : Sim α x (mon z [a]) p := by
  change Sim α x (mul (factor z a) unit) p
  simpa only [Sim,GridPoly.mul,GridPoly.C,add_zero,mul_one] using h.mul sim_unit

theorem sim_cons (h : Sim α x (factor z a) p) (hh : Sim α x (mon z l) q) :
    Sim α x (mon z (a::l)) (p.mul q) := h.mul hh

end Models

section Primitive
open Primrec
attribute [local irreducible] Primrec pow mul sub total product pull code checkRow generate

theorem pr_localFactor : Primrec₂ localFactor :=
  .mk (pair (const true) (pair fst (pair snd (const 1))))
theorem pr_ambient : Primrec₂ (fun p k => ambient p k) :=
  .mk (pair (const false) (pair (const []) (pair fst snd)))

theorem pr_factor : Primrec₂ factor := by
  have hc : Primrec (fun x : List ℕ × Factor => x.2.2.1.map (code x.1)) :=
    list_map (g := fun (x : List ℕ × Factor) => code x.1)
      (fst.comp (snd.comp snd)) (.mk (pr_code.comp (fst.comp fst) snd))
  have hp : Primrec (fun x : List ℕ × Factor => x.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  exact .mk (pr_pow.comp
    (Primrec.cond (fst.comp snd) (pr_pull.comp hc hp) (pr_code.comp fst hp))
    (snd.comp (snd.comp (snd.comp snd))))

attribute [local irreducible] factor
theorem pr_mon : Primrec₂ mon :=
  .mk (pr_product.comp (list_map (g := fun (x : List ℕ × List Factor) => factor x.1)
    snd (.mk (pr_factor.comp (fst.comp fst) snd))))

attribute [local irreducible] mon
theorem pr_difference : Primrec₂ difference :=
  .mk (pr_sub.comp (pr_mon.comp snd (fst.comp fst)) (pr_mon.comp snd (snd.comp fst)))

end Primitive


abbrev Sections := List Poly × List Poly × List Poly
abbrev Frame := Transfer × Sections
abbrev Matrix := List (List Row)
abbrev Addr := ℕ × ℕ

def omega (a : Frame) (j : ℕ) : Factor := localFactor a.1.1 (a.2.1.getD j [])
def sigma (a : Frame) (j : ℕ) : Factor := localFactor a.1.1 (a.2.2.1.getD j [])
def upsilon (a : Frame) (j : ℕ) : Factor := localFactor a.1.1 (a.2.2.2.getD j [])
def atChart (fs : List Frame) (i : ℕ) := fs.getD i (([],[],[]),[],[],[])

def trW (fs : List Frame) (o : Frame) (a : Addr) : Claim :=
  let f := atChart fs a.1
  ([omega f a.2, ambient f.1.2.2], [omega o a.2])

def trS (fs : List Frame) (o : Frame) (k : ℕ) (a : Addr) : Claim :=
  let f := atChart fs a.1
  ([sigma f a.2, ambient f.1.2.2, ambient f.1.2.1 k], [sigma o a.2])

def trU (fs : List Frame) (o : Frame) (k : ℕ) (a : Addr) : Claim :=
  let f := atChart fs a.1
  ([upsilon f a.2, ambient f.1.2.1 k], [upsilon o a.2])

def block (o : Frame) (b : Binding) (a : Addr) : Claim :=
  ([sigma o ((b.2.2.getD a.1 []).getD a.2 0)],[omega o a.1, upsilon o a.2])

def ratioS (o : Frame) (b : Binding) (a : Addr) : Claim :=
  ([ambient (b.1.1.getD a.2 []),sigma o b.2.1.1],[sigma o a.2])

def ratioU (o : Frame) (b : Binding) (a : Addr) : Claim :=
  ([ambient (b.1.2.getD a.2 []),upsilon o b.2.1.2.1],[upsilon o a.2])

def verify (c : Coeff) (n : ℕ) (G : List Poly) (x y : ℕ)
    (p : Addr → Claim) (r : Matrix) : Bool :=
  decide (r.length = x) && (List.range x).all fun i =>
    decide ((r.getD i []).length = y) && (List.range y).all fun j =>
      checkRow c n G (difference (p (i,j))) ((r.getD i []).getD j (0,[]))

def matrix {m x y : ℕ} (l : Fin x → Fin y → PortalPowerRow m) : Matrix :=
  List.ofFn fun i => List.ofFn fun j => raw (l i j)

theorem verify_iff {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {c : Coeff} (hc : c.Represents α) {n x y : ℕ} (G : List Poly)
    {p : Addr → Claim} {t : Fin x → Fin y → GridPoly K n}
    (ht : ∀ i j, Runs α (difference (p (i.val,j.val))) (t i j))
    (l : Fin x → Fin y → PortalPowerRow G.length) :
    verify c n G x y p (matrix l) = true ↔
      ∀ i j, PortalPowerRow.check α G (t i j) (l i j) = true := by
  simp only [verify,matrix,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    eq_self_iff_true,true_and,List.all_eq_true,List.mem_range]
  constructor
  · intro h i j
    have h' := (h i.val i.isLt).2 j.val j.isLt
    rw [get_reg,get_reg,row_eq hc G (ht i j)] at h'
    exact h'
  · intro h i hi
    refine ⟨?_,fun j hj => ?_⟩
    · apply decide_eq_true
      rw [get_reg _ (⟨i,hi⟩ : Fin x),List.length_ofFn]
    rw [get_reg _ (⟨i,hi⟩ : Fin x)]
    rw [get_reg _ (⟨j,hj⟩ : Fin y),row_eq hc G (ht ⟨i,hi⟩ ⟨j,hj⟩)]
    exact h _ _

section Models
variable {K ι σ : Type} [Field K] [CharZero K] (α : K) {m n r s : ℕ}
    (H : HeightSystem ι σ m) (t : HeightTransfer (fun _ : ι => n))
    (e : Fin r ≃ ι) (f : Fin s ≃ σ) (v : H.Normalization) (i : σ)

def frame (j : ι) : Frame :=
  ((List.ofFn (t.coord j),t.hyp j,t.log j),List.ofFn (fun h => H.w j (f h)),
    List.ofFn (H.s j),List.ofFn (H.u j))

def frames : List Frame := List.ofFn fun j => frame H t f (e j)

theorem frame_get (j : Fin r) : atChart (frames H t e f) j.val = frame H t f (e j) :=
  get_reg _ j _

variable (o : ι)

theorem trW_runs (a : Fin r) (b : Fin s) :
    Runs α (difference (trW (frames H t e f) (frame H t f o) (a.val,b.val)))
      (H.target α n o t v (.inl (e a,f b))) := by
  intro z x hz
  simp only [difference,trW,frame_get,omega,frame,get_reg,HeightSystem.target]
  exact (sim_cons (sim_local hz _ _) (sim_single (sim_ambient hz _))).sub
    (sim_single (sim_local hz _ _))

theorem trS_runs (a : Fin r) (b : Fin H.n) :
    Runs α (difference (trS (frames H t e f) (frame H t f o) H.power (a.val,b.val)))
      (H.target α n o t v (.inr (.inl (e a,b)))) := by
  intro z x hz
  simp only [difference,trS,frame_get,sigma,frame,get_reg,HeightSystem.target]
  exact (sim_cons (sim_local hz _ _) (sim_cons (sim_ambient hz _)
    (sim_single (sim_power hz _ _)))).sub (sim_single (sim_local hz _ _))

theorem trU_runs (a : Fin r) (b : Fin m) :
    Runs α (difference (trU (frames H t e f) (frame H t f o) H.power (a.val,b.val)))
      (H.target α n o t v (.inr (.inr (.inl (e a,b))))) := by
  intro z x hz
  simp only [difference,trU,frame_get,upsilon,frame,get_reg,HeightSystem.target]
  exact (sim_cons (sim_local hz _ _) (sim_single (sim_power hz _ _))).sub
    (sim_single (sim_local hz _ _))

theorem block_runs (a : Fin s) (b : Fin m) :
    Runs α (difference (block (frame H t f o) (binding H f v i) (a.val,b.val)))
      (H.target α n o t v (.inr (.inr (.inr (.inl (f a,b)))))) := by
  intro z x hz
  simp only [difference,block,sigma,omega,upsilon,binding,frame,get_reg,HeightSystem.target]
  exact (sim_single (sim_local hz _ _)).sub
    (sim_cons (sim_local hz _ _) (sim_single (sim_local hz _ _)))

theorem ratioS_runs (a : Fin 1) (b : Fin H.n) :
    Runs α (difference (ratioS (frame H t f o) (binding H f v i) (a.val,b.val)))
      (H.target α n o t v (.inr (.inr (.inr (.inr (.inl b)))))) := by
  intro z x hz
  simp only [difference,ratioS,sigma,binding,frame,get_reg,HeightSystem.target]
  exact (sim_cons (sim_ambient hz _) (sim_single (sim_local hz _ _))).sub
    (sim_single (sim_local hz _ _))

theorem ratioU_runs (a : Fin 1) (b : Fin m) :
    Runs α (difference (ratioU (frame H t f o) (binding H f v i) (a.val,b.val)))
      (H.target α n o t v (.inr (.inr (.inr (.inr (.inr b)))))) := by
  intro z x hz
  simp only [difference,ratioU,upsilon,binding,frame,get_reg,HeightSystem.target]
  exact (sim_cons (sim_ambient hz _) (sim_single (sim_local hz _ _))).sub
    (sim_single (sim_local hz _ _))

end Models


section Primitive
open Primrec
attribute [local irreducible] Primrec pow mul sub total product pull code checkRow generate

attribute [local irreducible] localFactor ambient
theorem pr_omega : Primrec₂ omega :=
  .mk (pr_localFactor.comp (fst.comp (fst.comp fst))
    ((list_getD []).comp (fst.comp (snd.comp fst)) snd))

theorem pr_sigma : Primrec₂ sigma :=
  .mk (pr_localFactor.comp (fst.comp (fst.comp fst))
    ((list_getD []).comp (fst.comp (snd.comp (snd.comp fst))) snd))

theorem pr_upsilon : Primrec₂ upsilon :=
  .mk (pr_localFactor.comp (fst.comp (fst.comp fst))
    ((list_getD []).comp (snd.comp (snd.comp (snd.comp fst))) snd))

theorem pr_atChart : Primrec₂ atChart := list_getD (([],[],[]),[],[],[])

variable {A : Type} [Primcodable A] {m n x y : A → ℕ} {c : A → Coeff}
    {G : A → List Poly} {p : A → Addr → Claim} {r : A → Matrix}
    {fs : A → List Frame} {o : A → Frame} {b : A → Binding}

attribute [local irreducible] omega sigma upsilon atChart
theorem pr_trW (hs : Primrec fs) (ho : Primrec o) :
    Primrec₂ fun a => trW (fs a) (o a) := by
  have hf : Primrec (fun a : A × Addr => atChart (fs a.1) a.2.1) :=
    pr_atChart.comp (hs.comp fst) (fst.comp snd)
  exact .mk (pair (list_cons.comp (pr_omega.comp hf (snd.comp snd))
    (list_cons.comp (pr_ambient.comp (snd.comp (snd.comp (fst.comp hf))) (const 1)) (const [])))
    (list_cons.comp (pr_omega.comp (ho.comp fst) (snd.comp snd)) (const [])))

theorem pr_trS (hs : Primrec fs) (ho : Primrec o) (hm : Primrec m) :
    Primrec₂ fun a => trS (fs a) (o a) (m a) := by
  have hf : Primrec (fun a : A × Addr => atChart (fs a.1) a.2.1) :=
    pr_atChart.comp (hs.comp fst) (fst.comp snd)
  have hg := snd.comp (fst.comp hf)
  exact .mk (pair (list_cons.comp (pr_sigma.comp hf (snd.comp snd))
    (list_cons.comp (pr_ambient.comp (snd.comp hg) (const 1))
      (list_cons.comp (pr_ambient.comp (fst.comp hg) (hm.comp fst)) (const []))))
    (list_cons.comp (pr_sigma.comp (ho.comp fst) (snd.comp snd)) (const [])))

theorem pr_trU (hs : Primrec fs) (ho : Primrec o) (hm : Primrec m) :
    Primrec₂ fun a => trU (fs a) (o a) (m a) := by
  have hf : Primrec (fun a : A × Addr => atChart (fs a.1) a.2.1) :=
    pr_atChart.comp (hs.comp fst) (fst.comp snd)
  have hg := snd.comp (fst.comp hf)
  exact .mk (pair (list_cons.comp (pr_upsilon.comp hf (snd.comp snd))
    (list_cons.comp (pr_ambient.comp (fst.comp hg) (hm.comp fst)) (const [])))
    (list_cons.comp (pr_upsilon.comp (ho.comp fst) (snd.comp snd)) (const [])))

theorem pr_block (ho : Primrec o) (hb : Primrec b) :
    Primrec₂ fun a => block (o a) (b a) := by
  have hi : Primrec (fun a : A × Addr => ((b a.1).2.2.getD a.2.1 []).getD a.2.2 0) :=
    (list_getD 0).comp ((list_getD []).comp ((snd.comp (snd.comp hb)).comp fst)
      (fst.comp snd)) (snd.comp snd)
  exact .mk (pair (list_cons.comp (pr_sigma.comp (ho.comp fst) hi) (const []))
    (list_cons.comp (pr_omega.comp (ho.comp fst) (fst.comp snd))
      (list_cons.comp (pr_upsilon.comp (ho.comp fst) (snd.comp snd)) (const []))))

theorem pr_ratioS (ho : Primrec o) (hb : Primrec b) :
    Primrec₂ fun a => ratioS (o a) (b a) := by
  have hi := fst.comp (fst.comp (snd.comp hb))
  have hj := fst.comp (fst.comp hb)
  exact .mk (pair (list_cons.comp
    (pr_ambient.comp ((list_getD []).comp (hj.comp fst) (snd.comp snd)) (const 1))
    (list_cons.comp (pr_sigma.comp (ho.comp fst) (hi.comp fst)) (const [])))
    (list_cons.comp (pr_sigma.comp (ho.comp fst) (snd.comp snd)) (const [])))

theorem pr_ratioU (ho : Primrec o) (hb : Primrec b) :
    Primrec₂ fun a => ratioU (o a) (b a) := by
  have hi := fst.comp (snd.comp (fst.comp (snd.comp hb)))
  have hj := snd.comp (fst.comp hb)
  exact .mk (pair (list_cons.comp
    (pr_ambient.comp ((list_getD []).comp (hj.comp fst) (snd.comp snd)) (const 1))
    (list_cons.comp (pr_upsilon.comp (ho.comp fst) (hi.comp fst)) (const [])))
    (list_cons.comp (pr_upsilon.comp (ho.comp fst) (snd.comp snd)) (const [])))

attribute [local irreducible] difference
theorem pr_verify (hc : Primrec c) (hn : Primrec n) (hg : Primrec G)
    (hx : Primrec x) (hy : Primrec y) (hp : Primrec₂ p) (hr : Primrec r) :
    Primrec fun a => verify (c a) (n a) (G a) (x a) (y a) (p a) (r a) := by
  have hrow : Primrec (fun a : A × ℕ => (r a.1).getD a.2 []) :=
    (list_getD []).comp (hr.comp fst) snd
  have hget : Primrec (fun a : (A × ℕ) × ℕ =>
      ((r a.1.1).getD a.1.2 []).getD a.2 (0,[])) :=
    (list_getD (0,[])).comp (hrow.comp fst) snd
  have hp' : Primrec (fun a : (A × ℕ) × ℕ => p a.1.1 (a.1.2,a.2)) :=
    hp.comp (fst.comp fst) (pair (snd.comp fst) snd)
  have hq : Primrec₂ (fun a : (A × ℕ) × ℕ => difference (p a.1.1 (a.1.2,a.2))) :=
    .mk (pr_difference.comp (hp'.comp fst) snd)
  have hcheck := pr_checkRow (hc.comp (fst.comp fst)) (hn.comp (fst.comp fst))
    (hg.comp (fst.comp fst)) hq hget
  have hu := pr_all (g := fun (v : A × ℕ) j =>
    checkRow (c v.1) (n v.1) (G v.1) (difference (p v.1 (v.2,j)))
      (((r v.1).getD v.2 []).getD j (0,[]))) (list_range.comp (hy.comp fst)) (.mk hcheck)
  exact Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp hr) hx)
    (pr_all (g := fun (a : A) (i : ℕ) =>
      decide (((r a).getD i []).length = y a) && (List.range (y a)).all fun j =>
        checkRow (c a) (n a) (G a) (difference (p a (i,j)))
          (((r a).getD i []).getD j (0,[]))) (list_range.comp hx)
      (.mk (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp hrow) (hy.comp fst)) hu)))
end Primitive


/-- Six matrices, in the order of the six summands of HeightSystem.Test. -/
abbrev Matrices := Matrix × Matrix × Matrix × Matrix × Matrix × Matrix

def systemRows (c : Coeff) (n : ℕ) (G : List Poly) (fs : List Frame)
    (o k : ℕ) (b : Binding) (r : Matrices) : Bool :=
  let a := atChart fs o
  let w := b.2.2.length
  let s := b.1.1.length
  let u := b.1.2.length
  verify c n G fs.length w (trW fs a) r.1 &&
  verify c n G fs.length s (trS fs a k) r.2.1 &&
  verify c n G fs.length u (trU fs a k) r.2.2.1 &&
  verify c n G w u (block a b) r.2.2.2.1 &&
  verify c n G 1 s (ratioS a b) r.2.2.2.2.1 &&
  verify c n G 1 u (ratioU a b) r.2.2.2.2.2

section Models
variable {K ι σ : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {c : Coeff} {m n r s : ℕ}
    (H : HeightSystem ι σ m) (t : HeightTransfer (fun _ : ι => n))
    (e : Fin r ≃ ι) (f : Fin s ≃ σ) (v : H.Normalization) (i : σ)

def matrices {k : ℕ} (l : H.Test → PortalPowerRow k) : Matrices :=
  (matrix fun a b => l (.inl (e a,f b)),
   matrix fun a b => l (.inr (.inl (e a,b))),
   matrix fun a b => l (.inr (.inr (.inl (e a,b)))),
   matrix fun a b => l (.inr (.inr (.inr (.inl (f a,b))))),
   matrix fun (_ : Fin 1) b => l (.inr (.inr (.inr (.inr (.inl b))))),
   matrix fun (_ : Fin 1) b => l (.inr (.inr (.inr (.inr (.inr b))))))

theorem systemRows_iff (hc : c.Represents α) (G : List Poly) (o : Fin r)
    (l : H.Test → PortalPowerRow G.length) :
    systemRows c n G (frames H t e f) o.val H.power (binding H f v i) (matrices H e f l) = true ↔
      ∀ a, PortalPowerRow.check α G (H.target α n (e o) t v a) (l a) = true := by
  have hfs : (frames H t e f).length = r := List.length_ofFn
  have hw : (binding H f v i).2.2.length = s := List.length_ofFn
  have hs : (binding H f v i).1.1.length = H.n := List.length_ofFn
  have hu : (binding H f v i).1.2.length = m := List.length_ofFn
  simp only [systemRows,matrices,Bool.and_eq_true,hfs,hw,hs,hu,frame_get,
    verify_iff hc G (trW_runs α H t e f v (e o)),
    verify_iff hc G (trS_runs α H t e f v (e o)),
    verify_iff hc G (trU_runs α H t e f v (e o)),
    verify_iff hc G (block_runs α H t f v i (e o)),
    verify_iff hc G (ratioS_runs α H t f v i (e o)),
    verify_iff hc G (ratioU_runs α H t f v i (e o))]
  constructor
  · rintro ⟨⟨⟨⟨⟨hw,hs⟩,hu⟩,hb⟩,hps⟩,hpu⟩ (⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|k|k)
    · simpa using hw (e.symm j) (f.symm k)
    · simpa using hs (e.symm j) k
    · simpa using hu (e.symm j) k
    · simpa using hb (f.symm j) k
    · exact hps 0 k
    · exact hpu 0 k
  · intro h
    exact ⟨⟨⟨⟨⟨fun _ _ => h _,fun _ _ => h _⟩,fun _ _ => h _⟩,fun _ _ => h _⟩,
      fun _ _ => h _⟩,fun _ _ => h _⟩

end Models

section Primitive
open Primrec
attribute [local irreducible] Primrec pow mul sub total product pull code checkRow generate
variable {A : Type} [Primcodable A] {c : A → Coeff} {n o k : A → ℕ}
    {G : A → List Poly} {fs : A → List Frame} {b : A → Binding} {r : A → Matrices}

attribute [local irreducible] verify trW trS trU block ratioS ratioU atChart
theorem pr_systemRows (hc : Primrec c) (hn : Primrec n) (hg : Primrec G)
    (hf : Primrec fs) (ho : Primrec o) (hk : Primrec k) (hb : Primrec b) (hr : Primrec r) :
    Primrec fun a => systemRows (c a) (n a) (G a) (fs a) (o a) (k a) (b a) (r a) := by
  have ha := pr_atChart.comp hf ho
  have hfs := list_length.comp hf
  have hw := list_length.comp (snd.comp (snd.comp hb))
  have hs := list_length.comp (fst.comp (fst.comp hb))
  have hu := list_length.comp (snd.comp (fst.comp hb))
  have h₀ := pr_verify hc hn hg hfs hw (pr_trW hf ha) (fst.comp hr)
  have h₁ := pr_verify hc hn hg hfs hs (pr_trS hf ha hk) (fst.comp (snd.comp hr))
  have h₂ := pr_verify hc hn hg hfs hu (pr_trU hf ha hk) (fst.comp (snd.comp (snd.comp hr)))
  have hr' := snd.comp (snd.comp (snd.comp hr))
  have h₃ := pr_verify hc hn hg hw hu (pr_block ha hb) (fst.comp hr')
  have h₄ := pr_verify hc hn hg (const 1) hs (pr_ratioS ha hb) (fst.comp (snd.comp hr'))
  have h₅ := pr_verify hc hn hg (const 1) hu (pr_ratioU ha hb) (snd.comp (snd.comp hr'))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp h₀ h₁) h₂) h₃) h₄) h₅

end Primitive

#print axioms verify_iff
#print axioms systemRows_iff
#print axioms pr_systemRows

end OSP.Skolem.HeightMachine


namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

abbrev Covers := List (Generate × Generate)
def covering (c : Coeff) (n : ℕ) (fs : List Frame) (eqs : List (List Poly))
    (g : Covers) : Bool :=
  decide (fs.length = eqs.length) && decide (fs.length = g.length) &&
    ((fs.zip eqs).zip g).all fun a =>
      generate c n a.1.1.2.2.1 a.1.2 a.2.1 && generate c n a.1.1.2.2.2 a.1.2 a.2.2

def system (c : Coeff) (n : ℕ) (G : List Poly)
    (fs : List Frame) (eqs : List (List Poly)) (g : Covers)
    (o k : ℕ) (b : Binding) (r : Matrices) : Bool :=
  covering c n fs eqs g && systemRows c n G fs o k b r

theorem zip_tab {a b : Type} {r : ℕ} (x : Fin r → a) (y : Fin r → b) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn fun i => (x i,y i) := by
  apply List.ext_getElem <;> simp

section Models
variable {K ι σ : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {c : Coeff} {m n r s : ℕ}
    (H : HeightSystem ι σ m) (t : HeightTransfer (fun _ : ι => n))
    (e : Fin r ≃ ι) (f : Fin s ≃ σ) (v : H.Normalization) (i : σ)

def covers : Covers := List.ofFn fun a => (H.sr (e a),H.ur (e a))

theorem covering_iff (hc : c.Represents α) (q : ι → List Poly) :
    covering c n (frames H t e f) (List.ofFn fun a => q (e a)) (covers H e) = true ↔
      (∀ j, checkGeneratorCover n α (List.ofFn (H.s j)) (q j) (H.sr j) = true) ∧
      (∀ j, checkGeneratorCover n α (List.ofFn (H.u j)) (q j) (H.ur j) = true) := by
  simp only [covering,frames,covers,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    zip_tab,true_and,List.all_eq_true,List.forall_mem_ofFn_iff,frame,generate_eq hc]
  constructor
  · intro h
    exact ⟨fun j => by simpa using (h (e.symm j)).1,
      fun j => by simpa using (h (e.symm j)).2⟩
  · exact fun h a => ⟨h.1 (e a),h.2 (e a)⟩

theorem system_iff [Fintype ι] [Fintype σ] (hc : c.Represents α) (G : List Poly)
    (q : ι → List Poly) (o : Fin r) (l : H.Test → PortalPowerRow G.length) :
    system c n G (frames H t e f) (List.ofFn fun a => q (e a)) (covers H e)
      o.val H.power (binding H f v i) (matrices H e f l) = true ↔
    H.check α n (e o) q t v G l = true := by
  rw [system,Bool.and_eq_true,covering_iff H t e f hc q,
    systemRows_iff H t e f v i hc G o l]
  simp only [HeightSystem.check,Bool.and_eq_true,decide_eq_true_eq]

end Models

section Primitive
open Primrec
attribute [local irreducible] Primrec pow mul sub total product pull code checkRow generate
variable {A : Type} [Primcodable A] {c : A → Coeff} {n o k : A → ℕ}
    {G : A → List Poly} {fs : A → List Frame} {b : A → Binding} {r : A → Matrices}
    {g : A → Covers} {eqs : A → List (List Poly)}

theorem pr_covering (hc : Primrec c) (hn : Primrec n) (hf : Primrec fs)
    (hq : Primrec eqs) (hg : Primrec g) :
    Primrec fun a => covering (c a) (n a) (fs a) (eqs a) (g a) := by
  have hz := pr_zip.comp (pr_zip.comp hf hq) hg
  refine Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp hf) (list_length.comp hq))
    (Primrec.eq.decide.comp (list_length.comp hf) (list_length.comp hg)))
    (pr_all (g := fun (a : A) (x : (Frame × List Poly) × Generate × Generate) => generate (c a) (n a) x.1.1.2.2.1 x.1.2 x.2.1 &&
      generate (c a) (n a) x.1.1.2.2.2 x.1.2 x.2.2) hz ?_)
  have hs : Primrec (fun v : A × (Frame × List Poly) × Generate × Generate =>
      v.2.1.1.2.2) := snd.comp (snd.comp (fst.comp (fst.comp snd)))
  exact .mk (Primrec.and.comp
    (pr_generate (hc.comp fst) (hn.comp fst) (fst.comp hs) (snd.comp (fst.comp snd))
      (fst.comp (snd.comp snd)))
    (pr_generate (hc.comp fst) (hn.comp fst) (snd.comp hs) (snd.comp (fst.comp snd))
      (snd.comp (snd.comp snd))))

attribute [local irreducible] covering systemRows
theorem pr_system (hc : Primrec c) (hn : Primrec n) (hg : Primrec G)
    (hf : Primrec fs) (hq : Primrec eqs) (hu : Primrec g)
    (ho : Primrec o) (hk : Primrec k) (hb : Primrec b) (hr : Primrec r) :
    Primrec fun a => system (c a) (n a) (G a) (fs a) (eqs a) (g a)
        (o a) (k a) (b a) (r a) :=
  Primrec.and.comp (pr_covering hc hn hf hq hu)
    (pr_systemRows hc hn hg hf ho hk hb hr)

end Primitive
#print axioms system_iff
#print axioms pr_system
end OSP.Skolem.HeightMachine

