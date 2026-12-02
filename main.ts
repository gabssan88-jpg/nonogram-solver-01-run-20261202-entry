import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
const{min,max,exp,log,log1p,abs,floor,ceil}=Math,NG=-1/0;
const la=(a,b)=>a==NG?b:b==NG?a:a-b>20?a:b-a>20?b:(a<b?[a,b]=[b,a]:0,a+log1p(exp(b-a)));
const ML=160,MK=80,EB=new Int32Array(ML+1),FB=new Int32Array(ML+1),FW=new Uint8Array((MK+1)*(ML+1)),BW=new Uint8Array((MK+1)*(ML+2)),CE=new Uint8Array(ML),FM=new Int32Array(ML+1),LF=new Float64Array(ML),LE=new Float64Array(ML),PF=new Float64Array(ML+1),PE=new Float64Array(ML+1),AF=new Float64Array((MK+1)*(ML+1)),AB=new Float64Array((MK+1)*(ML+1)),DF=new Float64Array(ML+1);
function eL(c,cl,o){const L=c.length,k=cl.length;
for(let i=0;i<L;i++){EB[i+1]=EB[i]+(c[i]==2);FB[i+1]=FB[i]+(c[i]==1);}
const W1=L+1,W2=L+2;
for(let i=0;i<=L;i++)FW[i]=FB[i]==0;
for(let j=1;j<=k;j++)FW[j*W1]=0;
for(let j=1;j<=k;j++){const n=cl[j-1],o=j*W1,p=(j-1)*W1;for(let i=1;i<=L;i++){let ok=FW[o+i-1]&&c[i-1]!=1;const s=i-n;if(!ok&&s>=0&&EB[i]==EB[s])ok=j==1?FW[s]:s>=1&&c[s-1]!=1&&FW[p+s-1];FW[o+i]=ok;}}
if(!FW[k*W1+L])return 0;
for(let i=0;i<=L;i++)BW[k*W2+i]=FB[L]==FB[i];
for(let j=0;j<k;j++)BW[j*W2+L]=0;
for(let j=k-1;j>=0;j--){const n=cl[j],o=j*W2,p=(j+1)*W2;for(let i=L-1;i>=0;i--){let ok=c[i]!=1&&BW[o+i+1];const e=i+n;if(!ok&&e<=L&&EB[e]==EB[i])ok=j==k-1?BW[k*W2+e]:e<L&&c[e]!=1&&BW[p+e+1];BW[o+i]=ok;}}
for(let x=0;x<L;x++){CE[x]=0;if(c[x]==1)continue;for(let j=0;j<=k;j++)if(FW[j*W1+x]&&BW[j*W2+x+1]){CE[x]=1;break;}}
FM.fill(0,0,L+1);
for(let j=0;j<k;j++){const n=cl[j],o=j*W1,p=(j+1)*W2;for(let s=0;s+n<=L;s++){const e=s+n;if(EB[e]!=EB[s])continue;const lf=j==0?FW[s]:s>=1&&c[s-1]!=1&&FW[o+s-1];if(!lf)continue;const rt=j==k-1?BW[k*W2+e]:e<L&&c[e]!=1&&BW[p+e+1];if(!rt)continue;FM[s]++;FM[e]--;}}
let r=0;for(let x=0;x<L;x++){r+=FM[x];const f=r>0,e=CE[x];if(!f&&!e)return 0;o[x]=f&&e?0:f?1:2;}return 1;}
function wL(c,cl,pr,mg){const L=c.length,k=cl.length;
for(let i=0;i<L;i++){EB[i+1]=EB[i]+(c[i]==2);FB[i+1]=FB[i]+(c[i]==1);
if(!c[i]){const a=pr?pr[i]:0,e=exp(-abs(a)),q=log1p(e);LF[i]=a>=0?-q:a-q;LE[i]=a>=0?-a-q:-q;}else LF[i]=LE[i]=0;}
for(let i=0;i<L;i++){PF[i+1]=PF[i]+LF[i];PE[i+1]=PE[i]+LE[i];}
const W1=L+1;
for(let i=0;i<=L;i++)AF[i]=FB[i]==0?PE[i]:NG;
for(let j=1;j<=k;j++)AF[j*W1]=NG;
for(let j=1;j<=k;j++){const n=cl[j-1],o=j*W1,p=(j-1)*W1;for(let i=1;i<=L;i++){let v=NG;if(c[i-1]!=1&&AF[o+i-1]!=NG)v=AF[o+i-1]+LE[i-1];const s=i-n;if(s>=0&&EB[i]==EB[s]){let lf=NG;if(j==1)lf=AF[s];else if(s>=1&&c[s-1]!=1&&AF[p+s-1]!=NG)lf=AF[p+s-1]+LE[s-1];if(lf!=NG)v=la(v,lf+PF[i]-PF[s]);}AF[o+i]=v;}}
const tt=AF[k*W1+L];if(tt==NG)return 0;
for(let i=0;i<=L;i++)AB[k*W1+i]=FB[L]==FB[i]?PE[L]-PE[i]:NG;
for(let j=0;j<k;j++)AB[j*W1+L]=NG;
for(let j=k-1;j>=0;j--){const n=cl[j],o=j*W1,p=(j+1)*W1;for(let i=L-1;i>=0;i--){let v=NG;if(c[i]!=1&&AB[o+i+1]!=NG)v=AB[o+i+1]+LE[i];const e=i+n;if(e<=L&&EB[e]==EB[i]){let rt=NG;if(j==k-1)rt=AB[k*W1+e];else if(e<L&&c[e]!=1&&AB[p+e+1]!=NG)rt=LE[e]+AB[p+e+1];if(rt!=NG)v=la(v,PF[e]-PF[i]+rt);}AB[o+i]=v;}}
DF.fill(0,0,L+1);
for(let j=0;j<k;j++){const n=cl[j],o=j*W1,p=(j+1)*W1;for(let s=0;s+n<=L;s++){const e=s+n;if(EB[e]!=EB[s])continue;let lf=NG;if(j==0)lf=AF[s];else if(s>=1&&c[s-1]!=1&&AF[o+s-1]!=NG)lf=AF[o+s-1]+LE[s-1];if(lf==NG)continue;let rt=NG;if(j==k-1)rt=AB[k*W1+e];else if(e<L&&c[e]!=1&&AB[p+e+1]!=NG)rt=LE[e]+AB[p+e+1];if(rt==NG)continue;const lw=lf+PF[e]-PF[s]+rt-tt;if(lw>-30){const w=exp(lw);DF[s]+=w;DF[e]-=w;}}}
let r=0;for(let i=0;i<L;i++){r+=DF[i];mg[i]=c[i]==1?1:c[i]==2?0:min(1,max(0,r));}return 1;}
function pls(c,cl,cap){const L=c.length,k=cl.length,out=[],cur=new Int8Array(L),suf=new Int32Array(k+1);
for(let j=k-1;j>=0;j--)suf[j]=suf[j+1]+cl[j]+(j<k-1?1:0);
(function rec(j,pos){if(out.length>=cap)return;
if(j==k){for(let i=pos;i<L;i++){if(c[i]==1)return;cur[i]=2;}out.push(cur.slice());return;}
const n=cl[j],ls=L-suf[j];
for(let s=pos;s<=ls;s++){let ok=1;for(let i=pos;i<s;i++)if(c[i]==1){ok=0;break;}if(!ok)break;
for(let i=s;i<s+n;i++)if(c[i]==2){ok=0;break;}if(!ok)continue;
const e=s+n;if(j<k-1&&(e>=L||c[e]==1))continue;
for(let i=pos;i<s;i++)cur[i]=2;
for(let i=s;i<e;i++)cur[i]=1;
if(j<k-1){cur[e]=2;rec(j+1,e+1);}else rec(j+1,e);
if(out.length>=cap)return;}})(0,0);
return out;}
let WK=0,CL=[1,0],CH_R=null,CH_C=null;
function solveP(p,bd,attB){const W=p.W,H=p.H,R=p.rows,C=p.cols;
let lim=bd,AB=bd,se=1/0,so=0,th=7,bc=1e9,br=30,dp=.5,cs=3e5,c2=5e5,md=1;
const rm=new Float64Array(W*H),cm=new Float64Array(W*H),bel=new Float64Array(W*H),_c=new Int8Array(ML),_o=new Int8Array(ML),_p=new Float64Array(ML),_m=new Float64Array(ML),ru=new Int32Array(H),cu=new Int32Array(W);
const gi=(r,idx,t)=>r?idx*W+t:t*W+idx,U1=n=>new Uint8Array(n).fill(1),G0=()=>new Int8Array(W*H),over=()=>WK>lim||WK>se;
const mark=i=>{if(CH_R){CH_R[(i/W)|0]=1;CH_C[i%W]=1;}};
function unk(g){let n=0;for(let i=0;i<g.length;i++)if(!g[i])n++;return n;}
function lc(g,r,idx){const L=r?W:H,c=new Int8Array(L);for(let t=0;t<L;t++)c[t]=g[gi(r,idx,t)];return c;}
function verify(g){const co=c=>{const o=[];let r=0;for(const v of c){if(v==1)r++;else if(r>0){o.push(r);r=0;}}if(r>0)o.push(r);return o;},sm=(a,b)=>a.length==b.length&&a.every((v,i)=>v==b[i]);
for(let y=0;y<H;y++)if(!sm(co(lc(g,1,y)),R[y]))return 0;
for(let x=0;x<W;x++)if(!sm(co(lc(g,0,x)),C[x]))return 0;return 1;}
function prop(g,dr,dc){const rd=dr?dr.slice():U1(H),cd=dc?dc.slice():U1(W);
let more=1;
const pass=r=>{const n=r?H:W,L=r?W:H,dirty=r?rd:cd,other=r?cd:rd;let ch=0;
for(let idx=0;idx<n;idx++){if(!dirty[idx])continue;dirty[idx]=0;
let u=0;for(let t=0;t<L;t++){_c[t]=g[gi(r,idx,t)];if(!_c[t])u++;}
if(!u)continue;
const cq=r?R[idx]:C[idx];WK+=(L*(cq.length+1))>>7;
if(WK>lim)return 1;
if(!eL(_c.subarray(0,L),cq,_o)){CL=[r,idx];return 0;}
for(let t=0;t<L;t++){const i=gi(r,idx,t);if(!g[i]&&_o[t]){g[i]=_o[t];other[t]=1;ch=1;if(CH_R){if(r)CH_C[t]=1;else CH_R[t]=1;}}}}
return ch?2:3;};
while(more){more=0;let a=pass(1);if(a==0)return 0;if(a==1)return 1;if(a==2)more=1;
a=pass(0);if(a==0)return 0;if(a==1)return 1;if(a==2)more=1;}
return unk(g)?1:verify(g)?2:0;}
function belF(){for(let i=0;i<bel.length;i++)bel[i]=rm[i]+cm[i];}
function bp(g,rounds){const cl=v=>max(-25,min(25,v)),rd=CH_R?CH_R.slice():U1(H),cd=CH_C?CH_C.slice():U1(W);CH_R=new Uint8Array(H);CH_C=new Uint8Array(W);
const pass=r=>{const n=r?H:W,L=r?W:H,dirty=r?rd:cd,other=r?cd:rd,src=r?cm:rm,dst=r?rm:cm;let any=0;
for(let idx=0;idx<n;idx++){if(!dirty[idx])continue;dirty[idx]=0;
let u=0;for(let t=0;t<L;t++){const i=gi(r,idx,t);_c[t]=g[i];_p[t]=src[i];if(!_c[t])u++;}
if(!u)continue;
const cq=r?R[idx]:C[idx];WK+=3*((L*(cq.length+1))>>7);
if(WK>lim){belF();return 2;}
if(!wL(_c.subarray(0,L),cq,_p.subarray(0,L),_m))return 0;
for(let t=0;t<L;t++){const i=gi(r,idx,t);if(g[i])continue;
const p=min(1-1e-12,max(1e-12,_m[t])),nv=(1-dp)*dst[i]+dp*cl(log(p/(1-p))-_p[t]);
if(abs(nv-dst[i])>1e-3){other[t]=1;any=1;}dst[i]=nv;}}
return any?1:3;};
for(let round=0;round<rounds;round++){let a=pass(1);if(a==0)return 0;if(a==2)return 1;
const b=pass(0);if(b==0)return 0;if(b==2)return 1;
if(a==3&&b==3)break;}
belF();return 1;}
function lus(g){ru.fill(0);cu.fill(0);for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(!g[y*W+x]){ru[y]++;cu[x]++;}}
function probe(g,cap){let st=prop(g);if(st!=1)return st;
const probed=new Uint8Array(g.length);
for(let mx=8;mx<=cap;mx*=2){let moved=1;
while(moved&&WK<=lim&&WK<=se){moved=0;lus(g);const cand=[];
for(let i=0;i<g.length;i++)if(!g[i]&&!probed[i]){const m=min(ru[(i/W)|0],cu[i%W]);if(m<=mx)cand.push([m,i]);}
cand.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
for(const[,cell]of cand.slice(0,48)){if(g[cell])continue;if(WK>lim||WK>se)break;probed[cell]=1;
const y=(cell/W)|0,x=cell%W;
const dr=new Uint8Array(H),dc=new Uint8Array(W);dr[y]=1;dc[x]=1;
const tr=v=>{const q=g.slice();q[cell]=v;mark(cell);return{q,s:prop(q,dr,dc)};};
const a=tr(1);if(a.s==2){g.set(a.q);return 2;}
const b=tr(2);
if(b.s==2&&a.s==0){g.set(b.q);return 2;}
if(a.s==0&&b.s==0)return 0;
let ch=0;
if(a.s==0){g.set(b.q);ch=1;}
else if(b.s==0){g.set(a.q);ch=1;}
else{for(let i=0;i<g.length;i++)if(!g[i]&&a.q[i]&&a.q[i]==b.q[i]){g[i]=a.q[i];ch=1;}
if(ch){st=prop(g);if(st!=1)return st;}}
if(ch){moved=1;probed.fill(0);}
if(!unk(g))return verify(g)?2:0;}}
if(!unk(g))break;}
return unk(g)?1:verify(g)?2:0;}
function branch(list,make,d,rec){let co=0;
for(const v of list){const r=rec(make(v),d+1);if(r)return r;
if(so)co=1;so=0;
if(WK>lim){so=1;return null;}}
so=co;return null;}
function pickCell(g){lus(g);let best=-1,bs=1/0;
for(let i=0;i<g.length;i++){if(g[i])continue;const sc=abs(bel[i])+.08*min(ru[(i/W)|0],cu[i%W]);if(sc<bs){bs=sc;best=i;}}
return best;}
function core(g,d){
if(over()){so=1;return null;}
let st=probe(g,d==0?64:d<3?24:d<6?12:0);
if(st==2)return g;if(st==0)return null;
if(over()){so=1;return null;}
if(!bp(g,d<2?14:8))return null;
st=prop(g);if(st==2)return g;if(st==0)return null;
const best=pickCell(g);
if(best<0)return verify(g)?g:null;
return branch(bel[best]>=0?[1,2]:[2,1],v=>{const q=g.slice();q[best]=v;mark(best);return q;},d,core);}
function core2(g,d){
if(over()){so=1;return null;}
let st=probe(g,d==0?64:d<3?24:d<6?12:0);
if(st==2)return g;if(st==0)return null;
if(over()){so=1;return null;}
lus(g);let best=null;
const cons=(r,idx,u)=>{if(!u||u>26)return;
const pl=pls(lc(g,r,idx),r?R[idx]:C[idx],160);WK+=200+pl.length*30;
if(!pl.length){best={dead:1};return;}
if(pl.length>=160)return;
if(!best||pl.length<best.pl.length||pl.length==best.pl.length&&u<best.u)best={r,idx,u,pl};};
for(let y=0;y<H;y++)cons(1,y,ru[y]);
if(best&&best.dead)return null;
for(let x=0;x<W;x++)cons(0,x,cu[x]);
if(best&&best.dead)return null;
if(!best){
if(!bp(g,10))return null;
const bi=pickCell(g);
if(bi<0)return verify(g)?g:null;
return branch(bel[bi]>=0?[1,2]:[2,1],v=>{const q=g.slice();q[bi]=v;mark(bi);return q;},d,core2);}
const scored=best.pl.map(pl=>{let sc=0;for(let i=0;i<pl.length;i++){const c=gi(best.r,best.idx,i);if(!g[c])sc+=pl[i]==1?bel[c]:-bel[c];}return[sc,pl];});
scored.sort((a,b)=>b[0]-a[0]);
return branch(scored.map(s=>s[1]),pl=>{const q=g.slice();for(let i=0;i<pl.length;i++){const ci=gi(best.r,best.idx,i);q[ci]=pl[i];mark(ci);}return q;},d,core2);}
function solveCore(g){
se=WK+cs;so=0;
let r=core2(g.slice(),0);
if(r&&verify(r)){se=1/0;return r;}
if(!so){se=1/0;return null;}
se=WK+c2;so=0;
if(!bp(g,16)){se=1/0;return null;}
r=core(g.slice(),0);se=1/0;
return r&&verify(r)?r:null;}
function applyBatch(g,batch,vals){
if(WK>lim)return null;
const g1=g.slice();
for(let i=0;i<batch.length;i++){g1[batch[i]]=vals[i];mark(batch[i]);}
let st=prop(g1);
if(st==2)return g1;
if(st==1){const r=decSplit(g1);if(r)return r;}
if(WK>lim)return null;
if(batch.length==1){
const g2=g.slice();g2[batch[0]]=vals[0]==1?2:1;mark(batch[0]);
st=prop(g2);
if(st==2)return g2;
if(st==1)return decSplit(g2);
return null;}
const mid=ceil(batch.length/2);
return applyBatch(g,batch.slice(0,mid),vals.slice(0,mid));}
function pre(g){let st=prop(g);if(st==2)return g;if(st==0)return null;
if(unk(g)<=400)return solveCore(g);
if(!bp(g,br))return null;
st=prop(g);if(st==2)return g;if(st==0)return null;
if(unk(g)<=600){const sv=se;se=min(se,WK+2e5);st=probe(g,24);se=sv;if(st==2)return g;if(st==0)return null;if(unk(g)<=400)return solveCore(g);}
return 1;}
const candB=g=>{const c=[];for(let i=0;i<g.length;i++)if(!g[i])c.push([abs(bel[i]),i]);return c.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);};
function dec(g){
if(!md)return decSplit(g);
for(let it=0;it<160&&WK<=lim;it++){
const pr=pre(g);if(pr!=1)return pr;
for(let m=0;m<3;m++){
if(unk(g)<=400)break;
const cand=candB(g);
let batch=cand.filter(c=>c[0]>=th).map(c=>c[1]);
if(!batch.length)batch=cand.slice(0,32).map(c=>c[1]);
if(batch.length>bc)batch=batch.slice(0,bc);
for(const i of batch){g[i]=bel[i]>=0?1:2;mark(i);}
const st=prop(g);if(st==2)return g;if(st==0)return null;}}
return null;}
function decSplit(g){
if(WK>lim)return null;
const pr=pre(g);if(pr!=1)return pr;
if(unk(g)<=400)return decSplit(g);
lus(g);const cand=[];
for(let i=0;i<g.length;i++)if(!g[i])cand.push([abs(bel[i]),min(ru[(i/W)|0],cu[i%W]),i]);
cand.sort((a,b)=>b[0]-a[0]||a[1]-b[1]||a[2]-b[2]);
let batch=cand.filter(c=>c[0]>=th).map(c=>c[2]);
if(!batch.length)batch=cand.slice(0,8).map(c=>c[2]);
if(batch.length>bc)batch=batch.slice(0,bc);
return applyBatch(g,batch,batch.map(i=>bel[i]>=0?1:2));}

const CD=new Int32Array(W*H);let SEED=1,BN=0,BSZ=16,BTH=9;const rnd=()=>{SEED^=SEED<<13;SEED^=SEED>>>17;SEED^=SEED<<5;return(SEED>>>0)/4294967296;};
function confSet(g){const s=new Set();const[r,idx]=CL;const L=r?W:H;
for(let t=0;t<L;t++){const i=gi(r,idx,t);if(CD[i]>=0)s.add(i);}
return s;}
function bb(g,batch,vals,ix,d){
if(WK>lim)return bail();
if(ix==batch.length)return decR(g,d+1);
const cell=batch[ix];
let q=g.slice();q[cell]=vals[ix];CD[cell]=d;mark(cell);
let out=bb(q,batch,vals,ix+1,d);
if(out.r)return out;
if(WK>lim)return bail();
const c1=out.conf;
q=g.slice();q[cell]=vals[ix]==1?2:1;CD[cell]=d;mark(cell);
out=bb(q,batch,vals,ix+1,d);
if(out.r)return out;
if(WK>lim)return bail();
const merged=new Set();
if(c1)for(const c of c1)if(c!=cell)merged.add(c);
if(out.conf)for(const c of out.conf)if(c!=cell)merged.add(c);
return{conf:merged};}
const bail=()=>{so=1;return{conf:null};};
const tc=g=>{const r=solveCore(g);if(r)return{r};if(WK>lim)return bail();if(so)return{budget:1};return{conf:confSet(g)};};
const tc0=g=>{if(unk(g)>700)return null;const t=tc(g);return t.budget?null:t;};
function decR(g,d){
if(WK>lim)return bail();
let st=prop(g);if(st==2)return{r:g};if(st==0)return{conf:confSet(g)};
{const t=tc0(g);if(t)return t;}
if(!bp(g,40))return{conf:confSet(g)};
st=prop(g);if(st==2)return{r:g};if(st==0)return{conf:confSet(g)};
{const t=tc0(g);if(t)return t;}
{const sv=se;se=min(se,WK+15e4);st=probe(g,24);se=sv;if(st==2)return{r:g};if(st==0)return{conf:confSet(g)};const t=tc0(g);if(t)return t;}
const cand=candB(g).map(c=>[c[0]+(rnd()-.5)*BN,c[1]]).sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
let batch=cand.filter(c=>abs(bel[c[1]])>=BTH).slice(0,BSZ).map(c=>c[1]);
if(batch.length<4)batch=cand.slice(0,8).map(c=>c[1]);
batch.sort((a,b)=>abs(bel[a])-abs(bel[b])||a-b);
const vals=batch.map(i=>bel[i]>=0?1:2);
return bb(g,batch,vals,0,d);}
function attempt(a,allow){[th,bc,br,dp,cs,c2,md]=a;
lim=min(AB,WK+allow);rm.fill(0);cm.fill(0);CH_R=CH_C=null;
const r=dec(G0());lim=bd;
return r&&verify(r)?r:null;}
const AT=[[[7,48,12,.5,18e5,3e6,1],.22],[[8.5,256,14,.6,24e5,36e5,0],.45],[[6,24,12,.45,36e5,6e6,1],.3],[[7,32,12,.5,36e5,6e6,0],.25],[[9,64,16,.6,54e5,9e6,1],1]];
const abd=min(bd,attB);AB=abd;
for(const[a,f]of AT){if(WK>=abd)break;const r=attempt(a,floor(abd*f));if(r)return r;}
if(WK<bd){cs=7e5;c2=12e5;dp=.5;const rem0=bd-WK;
for(const[bn,bsz,bth,fr]of[[0,16,9,1],[3,16,9,.5],[5,24,7,1]]){if(WK>=bd)break;
BN=bn;BSZ=bsz;BTH=bth;SEED=424243+bn*77777+bsz;rm.fill(0);cm.fill(0);CH_R=CH_C=null;CD.fill(-1);so=0;lim=min(bd,WK+max(floor(rem0*.8),floor((bd-WK)*fr)));
const out=decR(G0(),0);
if(out.r&&verify(out.r))return out.r;}}
const g=G0();CH_R=CH_C=null;prop(g);bp(g,20);
for(let i=0;i<g.length;i++)if(!g[i])g[i]=bel[i]>=0?1:2;
return g;}
function parse(text){const ls=text.trim().split('\n'),[W,H]=ls[0].split(' ').map(Number),cl=l=>l.trim()=='0'?[]:l.trim().split(/\s+/).map(Number);
return{W,H,rows:ls.slice(1,1+H).map(cl),cols:ls.slice(1+H,1+H+W).map(cl)};}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const puzs=rd(I).sort().map(id=>({id,p:parse(rf(`${I}/${id}/puzzle.txt`,'utf8'))}));
const capOf=p=>{const a=p.W*p.H;return a<=900?2e5:a<=2500?6e5:22e5;},resOf=p=>{const a=p.W*p.H;return a<=900?5e4:a<=2500?2e5:6e5;};
let globalLeft=115e5;const done=new Set(),grids=new Map();
const ordered=[...puzs].sort((a,b)=>b.p.W*b.p.H-a.p.W*a.p.H);
function writeSol(id,p,grid){const out=[];
for(let y=0;y<p.H;y++){let row='';for(let x=0;x<p.W;x++)row+=grid[y*p.W+x]==1?'#':'.';out.push(row);}
mk(`${O}/${id}`,{recursive:true});wf(`${O}/${id}/solution.txt`,out.join('\n')+'\n');}
function runOne(id,p,cap,attB){WK=0;let grid=null;
try{grid=solveP(p,cap,attB);}catch(e){grid=null;}
globalLeft-=WK;
if(!grid||grid.length!=p.W*p.H)grid=new Int8Array(p.W*p.H);
grids.set(id,grid);writeSol(id,p,grid);return grid;}
function solvedOk(p,grid){const ck=(cells,cl)=>{let r=0;const o=[];for(const v of cells){if(v==1)r++;else if(r>0){o.push(r);r=0;}}if(r>0)o.push(r);return o.length==cl.length&&o.every((v,i)=>v==cl[i]);};
for(let y=0;y<p.H;y++){const c=[];for(let x=0;x<p.W;x++)c.push(grid[y*p.W+x]);if(!ck(c,p.rows[y]))return 0;}
for(let x=0;x<p.W;x++){const c=[];for(let y=0;y<p.H;y++)c.push(grid[y*p.W+x]);if(!ck(c,p.cols[x]))return 0;}
return 1;}
for(const{id,p}of ordered){
const reserve=puzs.filter(o=>!done.has(o.id)&&o.id!=id).reduce((s,o)=>s+resOf(o.p),0);
const c1=max(2e4,min(capOf(p),globalLeft-reserve));runOne(id,p,c1,c1);done.add(id);}
for(const{id,p}of ordered){
if(globalLeft<=0)break;
if(solvedOk(p,grids.get(id)))continue;
const left=ordered.filter(o=>!solvedOk(o.p,grids.get(o.id))).length;
runOne(id,p,max(2e4,min(55e5,floor(globalLeft/left*1.7))),12e5);}
for(const{id,p}of ordered){
if(globalLeft<=0)break;
if(solvedOk(p,grids.get(id)))continue;
const left=ordered.filter(o=>!solvedOk(o.p,grids.get(o.id))).length;
runOne(id,p,max(2e4,min(6e6,floor(globalLeft/left*1.3))),0);}
for(const{id,p}of puzs)writeSol(id,p,grids.get(id));
