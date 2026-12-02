// Tiny spreadsheet (SPEC.md). Errors {e} are thrown, operands coerced in order: the first met wins.
import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const [DIV,VAL,REF,NAME,NA,NUM,CIRC]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(e=>({e}));
const ty=t=>v=>typeof v==t,isN=ty('number'),isS=ty('string'),isB=ty('boolean'),isE=v=>!!v?.e,{min,max,abs}=Math;
const err=e=>{throw e};
const ok=v=>isE(v)?err(v):v;
const fin=x=>isFinite(x)?x:err(NUM);
const BOOL={__proto__:null,TRUE:true,FALSE:false};
const num=(v,m)=>isN(v)?v:isB(v)||v===null?+v
:(m=/^\s*([+-]?(\d+\.?\d*|\.\d+)(e[+-]?\d+)?)\s*(%?)\s*$/i.exec(v))?m[1]/(m[4]?100:1):err(VAL);
const txt=v=>isS(v)?v:v===null?'':isB(v)?v?'TRUE':'FALSE':String(+v.toPrecision(15));
const bool=v=>isB(v)?v:v===null||isN(v)?!!v:BOOL[v.toUpperCase()]??err(VAL);
const int=f=>Math.trunc(num(f()));
// number < text < boolean < blank or error
const rank=v=>isN(v)?0:isS(v)?1:isB(v)?2:3,BLANK=[0,'',false,null];
const ord=(a,b)=>{
if(a===null)a=BLANK[rank(b)];
if(b===null)b=BLANK[rank(a)];
const d=rank(a)-rank(b);
if(d)return d;
if(isS(a))a=a.toLowerCase(),b=b.toLowerCase();
return a<b?-1:a>b?1:0;
};
const CMP={'=':o=>!o,'<>':o=>!!o,'<':o=>o<0,'>':o=>o>0,'<=':o=>o<=0,'>=':o=>o>=0};
const bin=(o,f,g)=>{
if(o=='&')return txt(f())+txt(g());
if(CMP[o])return CMP[o](ord(f(),g()));
const a=num(f()),b=num(g());
if(o=='/'&&!b||o=='^'&&!a&&b<=0)err(o=='/'||b?DIV:NUM);
return fin(o=='+'?a+b:o=='-'?a-b:o=='*'?a*b:o=='/'?a/b:Math.pow(a,b));
};
// c*1000+r -> cell {v,f,rects}
let S;
const get=(c,r,x=S.get(c*1000+r))=>{
if(!x)return null;
if(x.v===undefined)try{x.v=x.f()??0}catch(e){x.v=e}
return x.v;
};
const cells=(q,out=[])=>{
for(let r=q.r1;r<=q.r2;r++)for(let c=q.c1;c<=q.c2;c++)out.push(get(c,r));
return out;
};
const stat=(A,how,xs=[],s=0)=>{
for(const f of A)for(const v of f.q?cells(f.q):[num(f())])if(isN(ok(v)))xs.push(v),s+=v;
return how(xs,s);
};
// t: 0 first equal, 1 last <=v, -1 last >=v
const look=(v,list,t,found=-1)=>{
for(let k=0;k<list.length;k++){
const x=list[k];
if(rank(x)!=rank(v))continue;
const o=ord(x,v);
if(!t){if(!o)return k}
else if(t*o<=0)found=k;
else break;
}
return found<0?err(NA):found;
};
const table=(v,q)=>v===null?err(NA):q||err(VAL);
const side=(A,left,t=txt(A[0]()),n=A[1]?int(A[1]):1)=>n<0?VAL:left?t.slice(0,n):n?t.slice(-n):'';
const DAY=864e5,EPOCH=25569,MAXD=2958465;
const part=(A,k,n=num(A[0]()))=>{
const d=new Date((Math.floor(n)-EPOCH)*DAY);
return n<61||n>=MAXD+1?NUM:[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];
};
const FN={
SUM:A=>stat(A,(xs,s)=>fin(s)),
AVERAGE:A=>stat(A,(xs,s)=>xs.length?fin(s/xs.length):DIV),
MIN:A=>stat(A,xs=>xs.length&&min(...xs)),
MAX:A=>stat(A,xs=>xs.length&&max(...xs)),
COUNT:(A,n=0)=>{
for(const f of A)if(f.q)n+=cells(f.q).filter(isN).length;
else try{const v=f();if(v!==null)num(v),n++}catch{} // number, boolean or numeric text
return n;
},
IF:(A,c=bool(A[0]()))=>c?A[1]():A[2]?A[2]():false,
VLOOKUP:A=>{
const v=A[0](),q=table(v,A[1].q),col=int(A[2]),approx=A[3]?bool(A[3]()):true;
return col<1?VAL:col>q.w?REF:get(q.c1+col-1,q.r1+look(v,cells({...q,c2:q.c1}),+approx));
},
INDEX:A=>{
const q=A[0].q||err(VAL);
let row=int(A[1]),col=A[2]?int(A[2]):1;
if(!A[2]&&q.h<2&&q.w>1)col=row,row=1;
return row<1||col<1?VAL:row>q.h||col>q.w?REF:get(q.c1+col-1,q.r1+row-1);
},
MATCH:A=>{
const v=A[0](),q=table(v,A[1].q),t=A[2]?int(A[2]):1;
return q.h>1&&q.w>1?NA:look(v,cells(q),Math.sign(t))+1;
},
CONCAT:(A,s='')=>{
for(const f of A)for(const v of f.q?cells(f.q):[f()])s+=txt(ok(v));
return s;
},
LEFT:A=>side(A,true),
RIGHT:A=>side(A,false),
LEN:A=>txt(A[0]()).length,
DATE:A=>{
const [y,m,d]=A.map(int);
// year 1900: clear of Date.UTC's 0-99 rule
const s=y<1900||y>9999?0:Date.UTC(1900,(y-1900)*12+m-1,d)/DAY+EPOCH;
return s>=61&&s<=MAXD?s:NUM;
},
YEAR:A=>part(A,0),
MONTH:A=>part(A,1),
DAY:A=>part(A,2),
};
// Arity: fewest*10+most.
const ARITY={IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11};
// 1 number, 2 string, 3-6 ref, 7 word, 8 op
const TOKEN=/\s*(?:(\d+(?:\.\d+)?)|"((?:[^"]|"")*)"|\$?([A-Z])\$?([1-9]\d{0,2})(?::\$?([A-Z])\$?([1-9]\d{0,2}))?(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|\S))/gy;
const LEVELS=['= <> < > <= >=','&','+ -','* /','^'].map(s=>s.split(' '));
const col=s=>s.charCodeAt(0)-64;
function compile(src,rects){
const T=[...src.matchAll(TOKEN)];
let i=0;
const is=op=>T[i]?.[8]===op;
const level=n=>{
let a=n<5?level(n+1):unary();
if(n==5)for(;is('%');i++){const f=a;a=()=>num(f())/100}
else while(LEVELS[n].includes(T[i]?.[8])){const o=T[i++][8],f=a,g=level(n+1);a=()=>bin(o,f,g)}
return a;
};
const unary=()=>{
if(!is('-')&&!is('+'))return primary();
const o=T[i++][8],f=unary();
return o=='+'?()=>f()/*not a ref*/:()=>-num(f())||0;
};
const primary=()=>{
const t=T[i++];
if(t[1])return()=>+t[1];
if(t[2]!=null)return()=>t[2].replaceAll('""','"');
if(t[3]){
const c=col(t[3]),r=+t[4],c2=t[5]?col(t[5]):c,r2=t[5]?+t[6]:r,f=t[5]?()=>err(VAL):()=>ok(get(c,r));
rects.push(f.q={c1:min(c,c2),r1:min(r,r2),c2:max(c,c2),r2:max(r,r2),w:abs(c-c2)+1,h:abs(r-r2)+1});
return f;
}
if(!t[7]){const e=level(0);i++;return e} // ( ... )
const w=t[7].toUpperCase(),A=[],ar=ARITY[w];
if(!is('('))return()=>BOOL[w]??err(NAME);
for(i++;!is(')');is(',')&&i++)A.push(level(0));
i++;
return()=>!FN[w]?err(NAME):A.length<(ar/10|0)||A.length>ar%10?err(VAL):ok(FN[w](A));
};
return level(0);
}
const reach=(x,y,seen)=>x.next.some(z=>z==y||!seen.has(z)&&seen.add(z)&&reach(z,y,seen));
for(const id of readdirSync(I).sort()){
S=new Map();
const F=[];
for(const line of readFileSync(`${I}/${id}/workbook.txt`,'utf8').split('\n')){
const [ref,s]=line.split('\t'),x={ref,c:col(ref),r:+ref.slice(1)};
if(s==null)continue;
if(s[0]=='=')x.f=compile(s.slice(1),x.rects=[]),F.push(x);
else x.v=s[0]=="'"?s.slice(1):BOOL[s]??(/^-?\d+(\.\d+)?$/.test(s)?+s:s);
S.set(x.c*1000+x.r,x);
}
for(const x of F)x.next=F.filter(y=>x.rects.some(q=>y.c>=q.c1&&y.c<=q.c2&&y.r>=q.r1&&y.r<=q.r2));
for(const x of F)if(reach(x,x,new Set))x.v=CIRC;
mkdirSync(`${O}/${id}`,{recursive:true});
writeFileSync(`${O}/${id}/values.txt`,F.map(({ref,c,r},v)=>(v=get(c,r),
`${ref}\t${isE(v)?v.e:isS(v)?JSON.stringify(v):isB(v)?txt(v):v||0}\n`)).join(''));
}
