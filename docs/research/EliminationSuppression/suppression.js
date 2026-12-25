// Exact symmetric solver. State (e,m,r): e = player 1 alive, m = alive players with no Stage-2 move left (0 and past movers),
// r = alive bystanders still to move. Outcome (alive1, j checker kills, x survivors among the m, y survivors among the r).
// Only open cells of (c,cr) are needed: SPE outcome sets are upper hemicontinuous, so a strict separation persists nearby.
const g=(a,b)=>b?g(b,a%b):a, lcm=(a,b)=>a/g(a,b)*b;
function solve(n,k,all){
  let L=1; for(let i=1;i<=n;i++)L=lcm(L,i); L*=2;            // payoffs scaled by L=2*lcm; cr is an integer
  if(L*4>Number.MAX_SAFE_INTEGER) throw 'big';
  const J=a=>Math.min(k,a-1);
  const den=[...new Set(Array.from({length:n-1},(_,i)=>i+2).map(a=>a*(a-J(a))))].sort((p,q)=>q-p); // thresholds 1/den increasing
  const br=new Set(); for(let a=1;a<=n;a++){br.add(L/a);for(let b=a+1;b<=n;b++)br.add(L/a-L/b);}
  const bs=[0,...[...br].sort((a,b)=>a-b)]; const crs=bs.map((b,i)=>i+1<bs.length?(b+bs[i+1])/2:b+2);
  const N=n+1, enc=(e,j,x,y)=>((e*N+j)*N+x)*N+y;
  const good=[];
  for(let ci=0;ci<=den.length;ci++){
    // cell: c in (1/den[ci-1], 1/den[ci])
    const kills=a=>a*(a-J(a))<=(ci<den.length?den[ci]:0);     // c< th[a]
    for(let ri=0;ri<crs.length;ri++){ const cr=crs[ri]; const memo=new Map();
      const S=(e,m,r)=>{ const key=(e*N+m)*N+r; let v=memo.get(key); if(v)return v;
        if(r==0){ if(!e)v=[enc(0,0,m,0)]; else {const a=m+1; v=(a>1&&kills(a))?[enc(1,J(a),m-J(a),0)]:[enc(1,0,m,0)];} memo.set(key,v);return v;}
        const acts=[[S(e,m+1,r-1),m+1,0]];
        if(e)acts.push([S(0,m+1,r-1),m+1,cr]);
        if(m)acts.push([S(e,m,r-1),m,cr]);
        if(r>1)acts.push([S(e,m+1,r-2),m+1,cr]);
        let bar=-Infinity; const cand=[];
        for(const [o,M,q] of acts){ let w=Infinity;
          for(const z of o){ const y=z%N,x=((z-y)/N)%N,al=z>=N*N*N?1:0;
            if(x>=1){const p=L/(al+x+y)-q; if(p<w)w=p; cand.push([p,z-N+1]);}
            if(x<M){ if(-q<w)w=-q; cand.push([-q,z]);} }
          if(w>bar)bar=w; }
        v=[...new Set(cand.filter(t=>t[0]>=bar).map(t=>t[1]))]; memo.set(key,v); return v; };
      const lin=o=>{const m=new Map();for(const z of o){const y=z%N,x=((z-y)/N)%N,al=z>=N*N*N?1:0,j=Math.floor(z/N/N)%N; const t=al?[1,1+x+y,j]:[0,1,0]; m.set(t.join(),t);}return [...m.values()];};
      const U=lin(S(1,1,n-2)),V=lin(S(1,0,n-2));
      // c in (lo,hi) as fractions
      let lo=ci?[1,den[ci-1]]:[0,1],hi=ci<den.length?[1,den[ci]]:[1,0]; let ok=true;
      const lt=(p,q)=>p[0]*q[1]<q[0]*p[1];
      for(const u of U)for(const v of V){ // u0/u1 - u2 c > v0/v1 - v2 c
        let a=u[0]*v[1]-v[0]*u[1], d=u[1]*v[1], s=u[2]-v[2]; // a/d > s c
        if(s==0){if(a<=0)ok=false;} else if(s>0){const b=[a,d*s]; if(lt(b,hi))hi=b;} else {const b=[-a,d*-s]; if(lt(lo,b))lo=b;} }
      if(ok&&lt(lo,hi)){good.push({ci,ri,cr:[bs[ri]/L,(bs[ri+1]??Infinity)/L],c:[lo[0]/lo[1],hi[0]/hi[1]]}); if(!all)return good;}
    }}
  return good;}
module.exports={solve};
// usage: node suppression.js [nmin nmax]   (default 4 16, a few seconds)
if(require.main===module){const a=+(process.argv[2]||4),b=+(process.argv[3]||16);let bad=0;
 const rule=(n,k)=>n==4?k==2:(k<=2||k==n-2||(k==3&&n%2==1));
 for(let n=a;n<=b;n++){const row=[];for(let k=1;k<=n-2;k++){const y=solve(n,k).length>0;if(y!==rule(n,k)){bad++;console.log('MISMATCH',n,k);}row.push(y?'Y':'.');}
  console.log(String(n).padStart(3),row.join(' '));}
 console.log(bad?bad+' mismatches':'all rows match the rule: k<=2, or k=n-2, or (k=3 and n odd); n=4: only k=2');}
