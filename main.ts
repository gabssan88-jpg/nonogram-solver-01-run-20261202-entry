import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
const NG=-Infinity;
const ladd=(a,b)=>{if(a===NG)return b;if(b===NG)return a;if(a<b){const t=a;a=b;b=t;}return a+Math.log1p(Math.exp(b-a));};
const ML=160,MK=80;
const EB=new Int32Array(ML+1),FB=new Int32Array(ML+1);
const FW=new Uint8Array((MK+1)*(ML+1)),BW=new Uint8Array((MK+1)*(ML+2));
const CE=new Uint8Array(ML),FM=new Int32Array(ML+1);
const LF=new Float64Array(ML),LE=new Float64Array(ML);
const PF=new Float64Array(ML+1),PE=new Float64Array(ML+1);
const AF=new Float64Array((MK+1)*(ML+1)),AB=new Float64Array((MK+1)*(ML+1));
const DF=new Float64Array(ML+1);
function exactLine(c,cl,o){
 const L=c.length,k=cl.length;
 for(let i=0;i<L;i++){EB[i+1]=EB[i]+(c[i]===2?1:0);FB[i+1]=FB[i]+(c[i]===1?1:0);}
 const nE=(a,b)=>EB[b]-EB[a]===0,nF=(a,b)=>FB[b]-FB[a]===0,W1=L+1;
 for(let i=0;i<=L;i++)FW[i]=nF(0,i)?1:0;
 for(let j=1;j<=k;j++)FW[j*W1]=0;
 for(let j=1;j<=k;j++){const n=cl[j-1];
  for(let i=1;i<=L;i++){let ok=FW[j*W1+i-1]===1&&c[i-1]!==1;const s=i-n;
   if(!ok&&s>=0&&nE(s,i))ok=j===1?FW[s]===1:(s>=1&&c[s-1]!==1&&FW[(j-1)*W1+s-1]===1);
   FW[j*W1+i]=ok?1:0;}}
 if(FW[k*W1+L]!==1)return false;
 const W2=L+2;
 for(let i=0;i<=L;i++)BW[k*W2+i]=nF(i,L)?1:0;
 for(let j=0;j<k;j++)BW[j*W2+L]=0;
 for(let j=k-1;j>=0;j--){const n=cl[j];
  for(let i=L-1;i>=0;i--){let ok=c[i]!==1&&BW[j*W2+i+1]===1;const e=i+n;
   if(!ok&&e<=L&&nE(i,e))ok=j===k-1?BW[k*W2+e]===1:(e<L&&c[e]!==1&&BW[(j+1)*W2+e+1]===1);
   BW[j*W2+i]=ok?1:0;}}
 for(let x=0;x<L;x++){CE[x]=0;if(c[x]===1)continue;
  for(let j=0;j<=k;j++)if(FW[j*W1+x]===1&&BW[j*W2+x+1]===1){CE[x]=1;break;}}
 FM.fill(0,0,L+1);
 for(let j=0;j<k;j++){const n=cl[j];
  for(let s=0;s+n<=L;s++){if(!nE(s,s+n))continue;
   const lf=j===0?FW[s]===1:(s>=1&&c[s-1]!==1&&FW[j*W1+s-1]===1);if(!lf)continue;
   const e=s+n,rt=j===k-1?BW[k*W2+e]===1:(e<L&&c[e]!==1&&BW[(j+1)*W2+e+1]===1);if(!rt)continue;
   FM[s]++;FM[e]--;}}
 let r=0;
 for(let x=0;x<L;x++){r+=FM[x];const f=r>0,e=CE[x]===1;if(!f&&!e)return false;o[x]=f&&e?0:f?1:2;}
 return true;
}
function weightedLine(c,cl,pr,mg){
 const L=c.length,k=cl.length;
 for(let i=0;i<L;i++){EB[i+1]=EB[i]+(c[i]===2?1:0);FB[i+1]=FB[i]+(c[i]===1?1:0);
  if(c[i]===0){const a=pr?pr[i]:0;
   if(a>=0){const e=Math.exp(-a);LF[i]=-Math.log1p(e);LE[i]=-a-Math.log1p(e);}
   else{const e=Math.exp(a);LF[i]=a-Math.log1p(e);LE[i]=-Math.log1p(e);}}
  else{LF[i]=0;LE[i]=0;}}
 for(let i=0;i<L;i++){PF[i+1]=PF[i]+LF[i];PE[i+1]=PE[i]+LE[i];}
 const nE=(a,b)=>EB[b]-EB[a]===0,nF=(a,b)=>FB[b]-FB[a]===0,W1=L+1;
 for(let i=0;i<=L;i++)AF[i]=nF(0,i)?PE[i]:NG;
 for(let j=1;j<=k;j++)AF[j*W1]=NG;
 for(let j=1;j<=k;j++){const n=cl[j-1];
  for(let i=1;i<=L;i++){let v=NG;
   if(c[i-1]!==1&&AF[j*W1+i-1]!==NG)v=AF[j*W1+i-1]+LE[i-1];
   const s=i-n;
   if(s>=0&&nE(s,i)){let lf=NG;
    if(j===1)lf=AF[s];else if(s>=1&&c[s-1]!==1&&AF[(j-1)*W1+s-1]!==NG)lf=AF[(j-1)*W1+s-1]+LE[s-1];
    if(lf!==NG)v=ladd(v,lf+(PF[i]-PF[s]));}
   AF[j*W1+i]=v;}}
 const tt=AF[k*W1+L];if(tt===NG)return false;
 for(let i=0;i<=L;i++)AB[k*W1+i]=nF(i,L)?(PE[L]-PE[i]):NG;
 for(let j=0;j<k;j++)AB[j*W1+L]=NG;
 for(let j=k-1;j>=0;j--){const n=cl[j];
  for(let i=L-1;i>=0;i--){let v=NG;
   if(c[i]!==1&&AB[j*W1+i+1]!==NG)v=AB[j*W1+i+1]+LE[i];
   const e=i+n;
   if(e<=L&&nE(i,e)){let rt=NG;
    if(j===k-1)rt=AB[k*W1+e];else if(e<L&&c[e]!==1&&AB[(j+1)*W1+e+1]!==NG)rt=LE[e]+AB[(j+1)*W1+e+1];
    if(rt!==NG)v=ladd(v,(PF[e]-PF[i])+rt);}
   AB[j*W1+i]=v;}}
 DF.fill(0,0,L+1);
 for(let j=0;j<k;j++){const n=cl[j];
  for(let s=0;s+n<=L;s++){if(!nE(s,s+n))continue;
   let lf=NG;
   if(j===0)lf=AF[s];else if(s>=1&&c[s-1]!==1&&AF[j*W1+s-1]!==NG)lf=AF[j*W1+s-1]+LE[s-1];
   if(lf===NG)continue;
   const e=s+n;let rt=NG;
   if(j===k-1)rt=AB[k*W1+e];else if(e<L&&c[e]!==1&&AB[(j+1)*W1+e+1]!==NG)rt=LE[e]+AB[(j+1)*W1+e+1];
   if(rt===NG)continue;
   const w=Math.exp(lf+(PF[e]-PF[s])+rt-tt);DF[s]+=w;DF[e]-=w;}}
 let r=0;
 for(let i=0;i<L;i++){r+=DF[i];mg[i]=c[i]===1?1:c[i]===2?0:Math.min(1,Math.max(0,r));}
 return true;
}
function placements(c,cl,cap){
 const L=c.length,k=cl.length,out=[],cur=new Int8Array(L),suf=new Int32Array(k+1);
 for(let j=k-1;j>=0;j--)suf[j]=suf[j+1]+cl[j]+(j<k-1?1:0);
 (function rec(j,pos){
  if(out.length>=cap)return;
  if(j===k){for(let i=pos;i<L;i++){if(c[i]===1)return;cur[i]=2;}out.push(cur.slice());return;}
  const n=cl[j],ls=L-suf[j];
  for(let s=pos;s<=ls;s++){let ok=true;
   for(let i=pos;i<s;i++)if(c[i]===1){ok=false;break;}
   if(!ok)break;
   for(let i=s;i<s+n;i++)if(c[i]===2){ok=false;break;}
   if(!ok)continue;
   const e=s+n;
   if(j<k-1&&(e>=L||c[e]===1))continue;
   for(let i=pos;i<s;i++)cur[i]=2;
   for(let i=s;i<e;i++)cur[i]=1;
   if(j<k-1){cur[e]=2;rec(j+1,e+1);}else rec(j+1,e);
   if(out.length>=cap)return;}
 })(0,0);
 return out;
}
class S{
 constructor(p,bd){this.W=p.W;this.H=p.H;this.R=p.rows;this.C=p.cols;this.bd=bd;this.wk=0;this.lim=bd;
  this.rm=new Float64Array(this.H*this.W);this.cm=new Float64Array(this.H*this.W);this.bel=new Float64Array(this.H*this.W);
  this._c=new Int8Array(ML);this._o=new Int8Array(ML);this._p=new Float64Array(ML);this._m=new Float64Array(ML);
  this.ru=new Int32Array(this.H);this.cu=new Int32Array(this.W);
  this.se=Infinity;this.so=false;this.th=7;this.bc=1e9;this.br=30;this.dp=0.5;this.cs=150000;this.c2=250000;this.md='commit';}
 unk(g){let n=0;for(const v of g)if(v===0)n++;return n;}
 verify(g){const W=this.W,H=this.H;
  const co=c=>{const o=[];let r=0;for(const v of c){if(v===1)r++;else if(r>0){o.push(r);r=0;}}if(r>0)o.push(r);return o;};
  const sm=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  for(let y=0;y<H;y++){const r=[];for(let x=0;x<W;x++)r.push(g[y*W+x]);if(!sm(co(r),this.R[y]))return false;}
  for(let x=0;x<W;x++){const r=[];for(let y=0;y<H;y++)r.push(g[y*W+x]);if(!sm(co(r),this.C[x]))return false;}
  return true;}
 prop(g,dr,dc){const W=this.W,H=this.H;
  const rd=dr?dr.slice():new Uint8Array(H).fill(1),cd=dc?dc.slice():new Uint8Array(W).fill(1);
  let more=true;
  while(more){more=false;
   for(let y=0;y<H;y++){if(!rd[y])continue;rd[y]=0;
    let u=0;for(let x=0;x<W;x++){this._c[x]=g[y*W+x];if(this._c[x]===0)u++;}
    if(!u)continue;
    if(++this.wk>this.lim)return 'stuck';
    if(!exactLine(this._c.subarray(0,W),this.R[y],this._o))return 'contradiction';
    for(let x=0;x<W;x++)if(g[y*W+x]===0&&this._o[x]!==0){g[y*W+x]=this._o[x];cd[x]=1;more=true;}}
   for(let x=0;x<W;x++){if(!cd[x])continue;cd[x]=0;
    let u=0;for(let y=0;y<H;y++){this._c[y]=g[y*W+x];if(this._c[y]===0)u++;}
    if(!u)continue;
    if(++this.wk>this.lim)return 'stuck';
    if(!exactLine(this._c.subarray(0,H),this.C[x],this._o))return 'contradiction';
    for(let y=0;y<H;y++)if(g[y*W+x]===0&&this._o[y]!==0){g[y*W+x]=this._o[y];rd[y]=1;more=true;}}}
  for(let i=0;i<g.length;i++)if(g[i]===0)return 'stuck';
  return this.verify(g)?'solved':'contradiction';}
 bp(g,rounds){const W=this.W,H=this.H;
  const cl=v=>Math.max(-25,Math.min(25,v));
  const rd=new Uint8Array(H).fill(1),cd=new Uint8Array(W).fill(1);
  for(let round=0;round<rounds;round++){let any=false;
   for(let y=0;y<H;y++){if(!rd[y])continue;rd[y]=0;
    let u=0;for(let x=0;x<W;x++){this._c[x]=g[y*W+x];this._p[x]=this.cm[y*W+x];if(this._c[x]===0)u++;}
    if(!u)continue;
    if(++this.wk>this.lim){this._bel();return true;}
    if(!weightedLine(this._c.subarray(0,W),this.R[y],this._p.subarray(0,W),this._m))return false;
    for(let x=0;x<W;x++){if(g[y*W+x]!==0)continue;
     const p=Math.min(1-1e-12,Math.max(1e-12,this._m[x]));
     const msg=cl(Math.log(p/(1-p))-this._p[x]);
     const nv=(1-this.dp)*this.rm[y*W+x]+this.dp*msg;
     if(Math.abs(nv-this.rm[y*W+x])>1e-3){cd[x]=1;any=true;}
     this.rm[y*W+x]=nv;}}
   for(let x=0;x<W;x++){if(!cd[x])continue;cd[x]=0;
    let u=0;for(let y=0;y<H;y++){this._c[y]=g[y*W+x];this._p[y]=this.rm[y*W+x];if(this._c[y]===0)u++;}
    if(!u)continue;
    if(++this.wk>this.lim){this._bel();return true;}
    if(!weightedLine(this._c.subarray(0,H),this.C[x],this._p.subarray(0,H),this._m))return false;
    for(let y=0;y<H;y++){if(g[y*W+x]!==0)continue;
     const p=Math.min(1-1e-12,Math.max(1e-12,this._m[y]));
     const msg=cl(Math.log(p/(1-p))-this._p[y]);
     const nv=(1-this.dp)*this.cm[y*W+x]+this.dp*msg;
     if(Math.abs(nv-this.cm[y*W+x])>1e-3){rd[y]=1;any=true;}
     this.cm[y*W+x]=nv;}}
   if(!any)break;}
  this._bel();return true;}
 _bel(){for(let i=0;i<this.bel.length;i++)this.bel[i]=this.rm[i]+this.cm[i];}
 lus(g){const W=this.W,H=this.H;this.ru.fill(0);this.cu.fill(0);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(g[y*W+x]===0){this.ru[y]++;this.cu[x]++;}}
 probe(g,cap){const W=this.W,H=this.H;
  let st=this.prop(g);if(st!=='stuck')return st;
  for(let mx=8;mx<=cap;mx*=2){let moved=true;
   while(moved&&this.wk<=this.lim&&this.wk<=this.se){moved=false;
    this.lus(g);
    const cand=[];
    for(let i=0;i<g.length;i++)if(g[i]===0){const y=(i/W)|0,x=i%W,m=Math.min(this.ru[y],this.cu[x]);if(m<=mx)cand.push([m,i]);}
    cand.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    for(const[,cell]of cand){
     if(g[cell]!==0)continue;
     if(this.wk>this.lim||this.wk>this.se)break;
     const y=(cell/W)|0,x=cell%W;
     const tr=v=>{const q=g.slice();q[cell]=v;const dr=new Uint8Array(H),dc=new Uint8Array(W);dr[y]=1;dc[x]=1;return{q,s:this.prop(q,dr,dc)};};
     const a=tr(1);if(a.s==='solved'){g.set(a.q);return 'solved';}
     const b=tr(2);
     if(b.s==='solved'&&a.s==='contradiction'){g.set(b.q);return 'solved';}
     if(a.s==='contradiction'&&b.s==='contradiction')return 'contradiction';
     let ch=false;
     if(a.s==='contradiction'){g.set(b.q);ch=true;}
     else if(b.s==='contradiction'){g.set(a.q);ch=true;}
     else{for(let i=0;i<g.length;i++)if(g[i]===0&&a.q[i]!==0&&a.q[i]===b.q[i]){g[i]=a.q[i];ch=true;}
      if(ch){st=this.prop(g);if(st!=='stuck')return st;}}
     if(ch)moved=true;
     if(this.unk(g)===0)return this.verify(g)?'solved':'contradiction';}}
   if(this.unk(g)===0)break;}
  return this.unk(g)===0?(this.verify(g)?'solved':'contradiction'):'stuck';}
 core(g,d){
  if(this.wk>this.lim||this.wk>this.se){this.so=true;return null;}
  let st=this.probe(g,d===0?64:12);
  if(st==='solved')return g;
  if(st==='contradiction')return null;
  if(this.wk>this.lim||this.wk>this.se){this.so=true;return null;}
  if(!this.bp(g,d<2?14:8))return null;
  st=this.prop(g);if(st==='solved')return g;if(st==='contradiction')return null;
  const W=this.W;
  this.lus(g);
  let best=-1,bs=Infinity;
  for(let i=0;i<g.length;i++){if(g[i]!==0)continue;const y=(i/W)|0,x=i%W;
   const sc=Math.abs(this.bel[i])+0.08*Math.min(this.ru[y],this.cu[x]);
   if(sc<bs){bs=sc;best=i;}}
  if(best<0)return this.verify(g)?g:null;
  const order=this.bel[best]>=0?[1,2]:[2,1];
  let co=false;
  for(const v of order){const q=g.slice();q[best]=v;const r=this.core(q,d+1);if(r)return r;
   if(this.so)co=true;this.so=false;
   if(this.wk>this.lim){this.so=true;return null;}}
  this.so=co;return null;}
 lc(g,isR,idx){const W=this.W,H=this.H,L=isR?W:H,c=new Int8Array(L);
  if(isR)for(let x=0;x<W;x++)c[x]=g[idx*W+x];else for(let y=0;y<H;y++)c[y]=g[y*W+idx];
  return c;}
 core2(g,d){
  if(this.wk>this.lim||this.wk>this.se){this.so=true;return null;}
  let st=this.probe(g,d===0?64:12);
  if(st==='solved')return g;
  if(st==='contradiction')return null;
  if(this.wk>this.lim||this.wk>this.se){this.so=true;return null;}
  const W=this.W,H=this.H;
  this.lus(g);
  let best=null;
  const cons=(isR,idx,u)=>{
   if(u===0||u>14)return;
   this.wk+=2;
   const pl=placements(this.lc(g,isR,idx),isR?this.R[idx]:this.C[idx],24);
   this.wk+=pl.length*3;
   if(pl.length===0){best={dead:true};return;}
   if(!best||pl.length<best.pl.length||(pl.length===best.pl.length&&u<best.u))best={isR,idx,u,pl};};
  for(let y=0;y<H;y++)cons(true,y,this.ru[y]);
  if(best&&best.dead)return null;
  for(let x=0;x<W;x++)cons(false,x,this.cu[x]);
  if(best&&best.dead)return null;
  if(!best){
   if(!this.bp(g,10))return null;
   let bi=-1,bs=Infinity;
   for(let i=0;i<g.length;i++){if(g[i]!==0)continue;const y=(i/W)|0,x=i%W;
    const sc=Math.abs(this.bel[i])+0.08*Math.min(this.ru[y],this.cu[x]);if(sc<bs){bs=sc;bi=i;}}
   if(bi<0)return this.verify(g)?g:null;
   const order=this.bel[bi]>=0?[1,2]:[2,1];
   let co=false;
   for(const v of order){const q=g.slice();q[bi]=v;const r=this.core2(q,d+1);if(r)return r;
    if(this.so)co=true;this.so=false;
    if(this.wk>this.lim){this.so=true;return null;}}
   this.so=co;return null;}
  const scored=best.pl.map(pl=>{let sc=0;const L=pl.length;
   for(let i=0;i<L;i++){const c=best.isR?best.idx*W+i:i*W+best.idx;if(g[c]===0)sc+=pl[i]===1?this.bel[c]:-this.bel[c];}
   return[sc,pl];});
  scored.sort((a,b)=>b[0]-a[0]);
  let co=false;
  for(const[,pl]of scored){const q=g.slice();const L=pl.length;
   for(let i=0;i<L;i++){const c=best.isR?best.idx*W+i:i*W+best.idx;q[c]=pl[i];}
   const r=this.core2(q,d+1);if(r)return r;
   if(this.so)co=true;this.so=false;
   if(this.wk>this.lim){this.so=true;return null;}}
  this.so=co;return null;}
 solveCore(g){
  this.se=this.wk+this.cs;this.so=false;
  let r=this.core(g.slice(),0);
  if(r&&this.verify(r)){this.se=Infinity;return r;}
  if(!this.so){this.se=Infinity;return null;}
  this.se=this.wk+this.c2;this.so=false;
  if(!this.bp(g,16)){this.se=Infinity;return null;}
  r=this.core2(g.slice(),0);
  this.se=Infinity;
  return r&&this.verify(r)?r:null;}
 applyBatch(g,batch,vals){
  if(this.wk>this.lim)return null;
  const g1=g.slice();
  for(let i=0;i<batch.length;i++)g1[batch[i]]=vals[i];
  let st=this.prop(g1);
  if(st==='solved')return g1;
  if(st==='stuck'){const r=this.decSplit(g1);if(r)return r;}
  if(this.wk>this.lim)return null;
  if(batch.length===1){
   const g2=g.slice();g2[batch[0]]=vals[0]===1?2:1;
   st=this.prop(g2);
   if(st==='solved')return g2;
   if(st==='stuck')return this.decSplit(g2);
   return null;}
  const mid=Math.ceil(batch.length/2);
  return this.applyBatch(g,batch.slice(0,mid),vals.slice(0,mid));}
 dec(g){
  if(this.md==='split')return this.decSplit(g);
  for(let it=0;it<80&&this.wk<=this.lim;it++){
   let st=this.prop(g);
   if(st==='solved')return g;
   if(st==='contradiction')return null;
   if(this.unk(g)<=300)return this.solveCore(g);
   if(!this.bp(g,this.br))return null;
   st=this.prop(g);if(st==='solved')return g;if(st==='contradiction')return null;
   if(this.unk(g)<=300)continue;
   const cand=[];
   for(let i=0;i<g.length;i++)if(g[i]===0)cand.push([Math.abs(this.bel[i]),i]);
   cand.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
   let batch=cand.filter(c=>c[0]>=this.th).map(c=>c[1]);
   if(batch.length===0)batch=cand.slice(0,32).map(c=>c[1]);
   if(batch.length>this.bc)batch=batch.slice(0,this.bc);
   for(const i of batch)g[i]=this.bel[i]>=0?1:2;}
  return null;}
 decSplit(g){
  if(this.wk>this.lim)return null;
  let st=this.prop(g);
  if(st==='solved')return g;
  if(st==='contradiction')return null;
  if(this.unk(g)<=300)return this.solveCore(g);
  if(!this.bp(g,this.br))return null;
  st=this.prop(g);if(st==='solved')return g;if(st==='contradiction')return null;
  if(this.unk(g)<=300)return this.decSplit(g);
  this.lus(g);
  const cand=[];
  for(let i=0;i<g.length;i++)if(g[i]===0){const y=(i/this.W)|0,x=i%this.W;cand.push([Math.abs(this.bel[i]),Math.min(this.ru[y],this.cu[x]),i]);}
  cand.sort((a,b)=>b[0]-a[0]||a[1]-b[1]||a[2]-b[2]);
  let batch=cand.filter(c=>c[0]>=this.th).map(c=>c[2]);
  if(batch.length===0)batch=cand.slice(0,8).map(c=>c[2]);
  if(batch.length>this.bc)batch=batch.slice(0,this.bc);
  const vals=batch.map(i=>this.bel[i]>=0?1:2);
  return this.applyBatch(g,batch,vals);}
 attempt(cfg,allow){
  this.th=cfg.th;this.bc=cfg.bc;this.br=cfg.br;this.dp=cfg.dp;this.cs=cfg.cs;this.c2=cfg.c2;this.md=cfg.md;
  this.lim=Math.min(this.bd,this.wk+allow);
  this.rm.fill(0);this.cm.fill(0);
  const g=new Int8Array(this.W*this.H);
  const r=this.dec(g);
  this.lim=this.bd;
  return r&&this.verify(r)?r:null;}
 solve(){
  const at=[
   {cfg:{th:7,bc:1e9,br:30,dp:0.5,cs:150000,c2:250000,md:'commit'},f:0.45},
   {cfg:{th:8.5,bc:256,br:32,dp:0.6,cs:200000,c2:300000,md:'split'},f:0.35},
   {cfg:{th:6,bc:1e9,br:30,dp:0.5,cs:300000,c2:500000,md:'commit'},f:1}];
  for(const a of at){
   if(this.wk>=this.bd)break;
   const r=this.attempt(a.cfg,Math.floor(this.bd*a.f));
   if(r)return r;}
  this.lim=this.bd;
  const g=new Int8Array(this.W*this.H);this.prop(g);this.bp(g,20);
  for(let i=0;i<g.length;i++)if(g[i]===0)g[i]=this.bel[i]>=0?1:2;
  return g;}
}
function parse(text){
 const ls=text.trim().split('\n');
 const[W,H]=ls[0].split(' ').map(Number);
 const cl=l=>l.trim()==='0'?[]:l.trim().split(/\s+/).map(Number);
 return{W,H,rows:ls.slice(1,1+H).map(cl),cols:ls.slice(1+H,1+H+W).map(cl)};
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input';
const O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ids=readdirSync(I).sort();
const puzs=ids.map(id=>({id,p:parse(readFileSync(join(I,id,'puzzle.txt'),'utf8'))}));
const capOf=p=>{const a=p.W*p.H;return a<=900?25000:a<=2500?90000:200000;};
const resOf=p=>{const a=p.W*p.H;return a<=900?8000:a<=2500?25000:60000;};
let globalLeft=650000;
const order=[...puzs].sort((a,b)=>b.p.W*b.p.H-a.p.W*a.p.H);
const done=new Set();
for(const{id,p}of order){
 const reserve=order.filter(o=>!done.has(o.id)&&o.id!==id).reduce((s,o)=>s+resOf(o.p),0);
 const cap=Math.max(6000,Math.min(capOf(p),globalLeft-reserve));
 let grid=null;
 try{
  const s=new S(p,cap);
  grid=s.solve();
  globalLeft-=s.wk;
 }catch(e){grid=null;}
 if(!grid||grid.length!==p.W*p.H)grid=new Int8Array(p.W*p.H);
 const out=[];
 for(let y=0;y<p.H;y++){let row='';for(let x=0;x<p.W;x++)row+=grid[y*p.W+x]===1?'#':'.';out.push(row);}
 mkdirSync(join(O,id),{recursive:true});
 writeFileSync(join(O,id,'solution.txt'),out.join('\n')+'\n');
 done.add(id);
}
